import Telephone.Lists
/-!
Building legal schedules one round at a time. The point: it is enough that every caller is
informed and makes at most one call. Calls to informed vertices are dropped, and of several calls
to the same receiver one is kept, so the rest is automatically a matching.
-/
namespace Telephone
variable {n : Nat} {g : Graph n}

/-- From the informed set `K` everyone can be informed in at most `t` rounds. -/
def Within (g : Graph n) (t : Nat) (K : List (Fin n)) : Prop :=
  ∃ rs, Run g K rs ∧ rs.length ≤ t

theorem within_done {K : List (Fin n)} (t : Nat) (h : ∀ v, v ∈ K) : Within g t K :=
  ⟨[], h, Nat.zero_le _⟩

theorem Within.mono {K : List (Fin n)} {t t' : Nat} (h : Within g t K) (ht : t ≤ t') :
    Within g t' K := by
  obtain ⟨rs, h1, h2⟩ := h
  exact ⟨rs, h1, Nat.le_trans h2 ht⟩

theorem matching_nodup {r : List (Fin n × Fin n)} (h1 : (r.map Prod.fst).Nodup)
    (h2 : (r.map Prod.snd).Nodup) (h3 : ∀ a ∈ r.map Prod.fst, a ∉ r.map Prod.snd) :
    (r.flatMap (fun e => [e.1, e.2])).Nodup := by
  induction r with
  | nil => exact List.nodup_nil
  | cons e r ih =>
    rw [List.map_cons, List.nodup_cons] at h1 h2
    have key : ∀ x, x ∈ r.flatMap (fun e => [e.1, e.2]) →
        x ∈ r.map Prod.fst ∨ x ∈ r.map Prod.snd := by
      intro x hx
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (List.mem_map_of_mem hc)
      · exact Or.inr (List.mem_map_of_mem hc)
    have a1 : e.1 ≠ e.2 := fun h => h3 e.1 (by simp) (by simp [h])
    have a2 : e.1 ∉ r.flatMap (fun e => [e.1, e.2]) := fun h => by
      rcases key _ h with h | h
      · exact h1.1 h
      · exact h3 e.1 (by simp) (List.mem_cons_of_mem _ h)
    have a3 : e.2 ∉ r.flatMap (fun e => [e.1, e.2]) := fun h => by
      rcases key _ h with h | h
      · exact h3 e.2 (List.mem_cons_of_mem _ h) (by simp)
      · exact h2.1 h
    have := ih h1.2 h2.2 fun a ha hb =>
      h3 a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
    show (e.1 :: e.2 :: r.flatMap (fun e => [e.1, e.2])).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, a3, this⟩
    rcases List.mem_cons.1 h with h | h
    · exact a1 h
    · exact a2 h

/-- One round. `C u v` proposes that `u` calls `v`. -/
theorem within_step {K : List (Fin n)} {t : Nat} (C : Fin n → Fin n → Prop)
    (hK : ∀ u v, C u v → u ∈ K) (he : ∀ u v, C u v → g.adj u v = true)
    (hf : ∀ u v w, C u v → C u w → v = w)
    (next : ∀ K' : List (Fin n), (∀ x ∈ K, x ∈ K') → (∀ u v, C u v → v ∈ K') → Within g t K') :
    Within g (t + 1) K := by
  classical
  let l := (vertices n).filter (fun v => decide (v ∉ K ∧ ∃ u, C u v))
  let f : Fin n → Fin n := fun v => if h : ∃ u, C u v then Classical.choose h else v
  have hl : ∀ v, v ∈ l ↔ (v ∉ K ∧ ∃ u, C u v) := fun v => by
    simp [l, List.mem_filter, mem_vertices]
  have hfv : ∀ v ∈ l, C (f v) v := fun v hv => by
    have h := ((hl v).1 hv).2
    simp only [f, dif_pos h]
    exact Classical.choose_spec h
  have hnd : l.Nodup := (nodup_vertices n).filter _
  let r : Round n := l.map (fun v => (f v, v))
  have r1 : r.map Prod.fst = l.map f := by simp [r, Function.comp_def]
  have r2 : r.map Prod.snd = l := by simp [r, Function.comp_def]
  obtain ⟨rs, hrs, hlen⟩ := next (K ++ r.map Prod.snd)
    (fun x hx => List.mem_append_left _ hx) (fun u v huv => by
      rw [r2]
      by_cases hv : v ∈ K
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ ((hl v).2 ⟨hv, u, huv⟩))
  by_cases h0 : l = []
  · have hr : r = [] := by simp [r, h0]
    rw [hr] at hrs
    simp only [List.map_nil, List.append_nil] at hrs
    exact ⟨rs, hrs, Nat.le_succ_of_le hlen⟩
  · refine ⟨r :: rs, ⟨⟨by simpa [r] using h0, ?_, ?_⟩, hrs⟩, by simp only [List.length_cons]; omega⟩
    · apply matching_nodup
      · rw [r1]
        exact nodup_map hnd fun x hx y hy e => hf (f x) x y (hfv x hx) (e ▸ hfv y hy)
      · rw [r2]; exact hnd
      · rw [r1, r2]
        intro a ha hal
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
        exact ((hl _).1 hal).1 (hK _ _ (hfv v hv))
    · intro e he'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he'
      exact ⟨hK _ _ (hfv v hv), ((hl v).1 hv).1, he _ _ (hfv v hv)⟩

end Telephone
