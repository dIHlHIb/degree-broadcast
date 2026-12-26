import Telephone.Exec
/-!
Distances from the originator, and the case of minimum degree at most two.
-/
namespace Telephone
variable {n : Nat} {g : Graph n}

/-- `dep` is the distance from `s`, and `par v` is a neighbour of `v` one step closer to `s`. -/
structure Dist (g : Graph n) (s : Fin n) (dep : Fin n → Nat) (par : Fin n → Fin n) : Prop where
  root : dep s = 0
  zero : ∀ v, dep v = 0 → v = s
  edge : ∀ u v, g.adj u v = true → dep v ≤ dep u + 1
  par_adj : ∀ v, v ≠ s → g.adj (par v) v = true
  par_dep : ∀ v, v ≠ s → dep (par v) + 1 = dep v

theorem exists_dist (hc : Connected g) (s : Fin n) : ∃ dep par, Dist g s dep par := by
  have hd : ∀ v, ∃ k, Walk g s k v ∧ ∀ j, Walk g s j v → k ≤ j := fun v => exists_least (hc s v)
  let dep : Fin n → Nat := fun v => Classical.choose (hd v)
  have h1 : ∀ v, Walk g s (dep v) v := fun v => (Classical.choose_spec (hd v)).1
  have h2 : ∀ v j, Walk g s j v → dep v ≤ j := fun v => (Classical.choose_spec (hd v)).2
  have zero : ∀ v, dep v = 0 → v = s := by
    intro v hv
    have := h1 v
    rw [hv] at this
    cases this; rfl
  have hp : ∀ v, ∃ u, v ≠ s → g.adj u v = true ∧ dep u + 1 = dep v := by
    intro v
    by_cases hv : v = s
    · exact ⟨v, fun h => absurd hv h⟩
    · have hw := h1 v
      generalize hk : dep v = k at hw
      cases hw with
      | nil => exact absurd rfl hv
      | @step k u _ hw ha =>
        refine ⟨u, fun _ => ⟨ha, ?_⟩⟩
        have a := h2 u _ hw
        have b := h2 v _ ((h1 u).step ha)
        omega
  refine ⟨dep, fun v => Classical.choose (hp v), ⟨?_, zero, ?_, ?_, ?_⟩⟩
  · have := h2 s 0 .nil; omega
  · exact fun u v h => h2 v _ ((h1 u).step h)
  · exact fun v hv => (Classical.choose_spec (hp v) hv).1
  · exact fun v hv => (Classical.choose_spec (hp v) hv).2

/-- An informed vertex next to an uninformed one, as long as someone is uninformed. -/
theorem exists_cut (hc : Connected g) {K : List (Fin n)} {s : Fin n} (hs : s ∈ K) {v : Fin n}
    (hv : v ∉ K) : ∃ u w, u ∈ K ∧ w ∉ K ∧ g.adj u w = true := by
  obtain ⟨k, hw⟩ := hc s v
  induction hw with
  | nil => exact absurd hs hv
  | @step k u w _ ha ih =>
    by_cases hu : u ∈ K
    · exact ⟨u, w, hu, hv, ha⟩
    · exact ih hu

/-- Informing one vertex per round. -/
theorem within_one_by_one (hc : Connected g) {s : Fin n} (t : Nat) (K : List (Fin n)) (hs : s ∈ K)
    (hK : K.Nodup) (ht : n ≤ K.length + t) : Within g t K := by
  induction t generalizing K with
  | zero =>
    apply within_done
    intro v
    apply Classical.byContradiction
    intro hv
    have := nodup_length_le (List.nodup_cons.2 ⟨hv, hK⟩)
    simp only [List.length_cons] at this
    omega
  | succ t ih =>
    by_cases h : ∀ v, v ∈ K
    · exact within_done _ h
    · obtain ⟨v, hv⟩ := Classical.not_forall.1 h
      obtain ⟨u, w, hu, hw, ha⟩ := exists_cut hc hs hv
      obtain ⟨rs, h1, h2⟩ := ih (K ++ [w]) (List.mem_append_left _ hs)
        (nodup_append hK (by simp) (fun x hx hxw => hw (by simp at hxw; exact hxw ▸ hx)))
        (by simp only [List.length_append, List.length_singleton]; omega)
      refine ⟨[(u, w)] :: rs, ⟨⟨by simp, ?_, ?_⟩, h1⟩, by simp only [List.length_cons]; omega⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [List.nodup_cons]
        refine ⟨fun h => hw ?_, by simp⟩
        simp at h
        exact h ▸ hu
      · intro e he
        simp at he
        subst he
        exact ⟨hu, hw, ha⟩

theorem minDegree_pos (hc : Connected g) (hn : 2 ≤ n) {d : Nat} (hd : MinDegree g d) : 1 ≤ d := by
  obtain ⟨v, hv⟩ := hd.2
  have : ∃ w : Fin n, w ≠ v := by
    by_cases h : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  obtain ⟨w, hw⟩ := this
  obtain ⟨u, x, hu, _, ha⟩ := exists_cut hc (K := [v]) (s := v) (by simp) (v := w) (by simpa using hw)
  simp at hu
  subst hu
  have : x ∈ (vertices n).filter (g.adj u) := List.mem_filter.2 ⟨mem_vertices x, ha⟩
  have := List.length_pos_of_mem this
  unfold degree at hv
  omega

theorem bound_small (hc : Connected g) (s : Fin n) {d : Nat} (hd : 1 ≤ d) (hd2 : d ≤ 2) (l : Nat) :
    Within g (3 * n / (d + 1) + l) [s] := by
  apply within_one_by_one hc _ _ (List.mem_singleton.2 rfl) (by simp)
  have : n ≤ 3 * n / (d + 1) + 1 := by
    have h : d = 1 ∨ d = 2 := by omega
    rcases h with rfl | rfl <;> omega
  simp only [List.length_singleton]
  omega

end Telephone
