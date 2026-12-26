import Telephone.Defs
/-!
Finite lists without repetition, used as finite sets.
-/
namespace Telephone

theorem mem_vertices {n : Nat} (v : Fin n) : v ∈ vertices n := by
  unfold vertices; rw [List.mem_ofFn]; exact ⟨v, rfl⟩

theorem nodup_vertices (n : Nat) : (vertices n).Nodup := by
  unfold vertices List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij h
  simp at h
  omega

theorem length_vertices (n : Nat) : (vertices n).length = n := by simp [vertices]

theorem Nodup.filter {α} {l : List α} (p : α → Bool) (h : l.Nodup) : (l.filter p).Nodup :=
  h.sublist List.filter_sublist

theorem nodup_append {α} {a b : List α} (ha : a.Nodup) (hb : b.Nodup)
    (h : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_append]
  exact ⟨ha, hb, fun x hx y hy e => h x hx (e ▸ hy)⟩

theorem nodup_map {α β} {f : α → β} {l : List α} (h : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2 fun x hx y hy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    have := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e
    exact h.1 (this ▸ hb)

/-- A list without repetition contained in another list is not longer. -/
theorem length_le_of_subset {α} [DecidableEq α] {a b : List α} (ha : a.Nodup)
    (h : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x a ih =>
    rw [List.nodup_cons] at ha
    have hx := h x (List.mem_cons_self ..)
    have := ih (b := b.erase x) ha.2 fun y hy =>
      (List.mem_erase_of_ne (fun e : y = x => ha.1 (e ▸ hy))).2 (h y (List.mem_cons_of_mem _ hy))
    have h2 := List.length_erase_of_mem hx
    have h3 := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- Pigeonhole: a longer list without repetition has a member outside a shorter one. -/
theorem exists_fresh {α} [DecidableEq α] {a b : List α} (ha : a.Nodup)
    (h : b.length < a.length) : ∃ x ∈ a, x ∉ b := by
  apply Classical.byContradiction
  intro hn
  have := length_le_of_subset ha (b := b) fun x hx =>
    Classical.byContradiction fun hb => hn ⟨x, hx, hb⟩
  omega

theorem length_filter_split {α} (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter fun x => !p x).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [List.filter_cons, h] <;> omega

theorem nodup_length_le {n : Nat} {l : List (Fin n)} (h : l.Nodup) : l.length ≤ n := by
  have := length_le_of_subset h (b := vertices n) fun x _ => mem_vertices x
  rwa [length_vertices] at this

theorem mem_filter' {α} {p : α → Prop} [DecidablePred p] {l : List α} {x : α} :
    x ∈ l.filter (fun y => decide (p y)) ↔ x ∈ l ∧ p x := by
  simp [List.mem_filter]

theorem div_mono {a b : Nat} (c : Nat) (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : 0 < c
  · rw [Nat.le_div_iff_mul_le hc]
    exact Nat.le_trans (Nat.div_mul_le_self a c) h
  · have : c = 0 := by omega
    subst this
    simp

/-- A nonempty set of numbers has a least element. -/
theorem exists_least {p : Nat → Prop} (h : ∃ k, p k) : ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases hj : ∃ j, j < k ∧ p j
    · obtain ⟨j, hjk, hp⟩ := hj
      exact ih j hjk hp
    · exact ⟨k, hk, fun j hp => Nat.le_of_not_lt fun hlt => hj ⟨j, hlt, hp⟩⟩

/-- A function on a nonempty finite list attains its maximum. -/
theorem exists_max {α} (f : α → Nat) {l : List α} (h : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases hl : l = []
    · subst hl; exact ⟨a, by simp, by simp⟩
    · obtain ⟨x, hx, hm⟩ := ih hl
      by_cases hax : f a ≤ f x
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hax
        · exact hm y hy
      · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.le_refl _
        · have := hm y hy; omega

end Telephone
