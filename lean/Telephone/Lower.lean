import Telephone.Layers
/-!
Every broadcast in the layered graph from its first vertex is slow: the last triple is reached
only through its first vertex, after at least `3 * u - 3` rounds, and from then on the number of
informed vertices in it at most doubles in each round.
-/
namespace Telephone

theorem calls_nodup {n : Nat} {r : Round n} (h : (r.flatMap (fun e => [e.1, e.2])).Nodup) :
    (r.map Prod.fst).Nodup ∧ (r.map Prod.snd).Nodup := by
  induction r with
  | nil => exact ⟨List.nodup_nil, List.nodup_nil⟩
  | cons e r ih =>
    have h' : (e.1 :: e.2 :: r.flatMap (fun e => [e.1, e.2])).Nodup := h
    rw [List.nodup_cons, List.nodup_cons] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    have hin : ∀ c ∈ r, c.1 ∈ r.flatMap (fun e => [e.1, e.2]) ∧
        c.2 ∈ r.flatMap (fun e => [e.1, e.2]) := fun c hc =>
      ⟨List.mem_flatMap.2 ⟨c, hc, by simp⟩, List.mem_flatMap.2 ⟨c, hc, by simp⟩⟩
    rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨⟨fun hm => ?_, (ih h3).1⟩, ⟨fun hm => ?_, (ih h3).2⟩⟩
    · obtain ⟨c, hc, hce⟩ := List.mem_map.1 hm
      exact h1 (List.mem_cons_of_mem _ (hce ▸ (hin c hc).1))
    · obtain ⟨c, hc, hce⟩ := List.mem_map.1 hm
      exact h2 (hce ▸ (hin c hc).2)

/-- Membership in the last triple. -/
def isLast (d u : Nat) (x : Fin (u * (d + 1) + 2)) : Bool := decide (3 * u - 3 ≤ layer d u x)

theorem isLast_iff {d u : Nat} {x} : isLast d u x = true ↔ 3 * u - 3 ≤ layer d u x := by
  simp [isLast]

/-- The only vertex in the first layer of the last triple. -/
theorem entrance {d u : Nat} (hd : 2 ≤ d) (hu : 2 ≤ u) {x y : Fin (u * (d + 1) + 2)}
    (hx : layer d u x = 3 * u - 3) (hy : layer d u y = 3 * u - 3) : x = y := by
  have key : ∀ x : Fin (u * (d + 1) + 2), layer d u x = 3 * u - 3 →
      x = vert d u (u - 1) 0 (by omega) (Nat.zero_le _) := by
    intro x hx
    rcases vert_cases x with ⟨q, r, hq, hr, rfl⟩ | rfl | rfl
    · rw [layer_vert] at hx
      have h1 := piece (d := d) (r := r)
      have hr0 : r = 0 := by
        apply Classical.byContradiction
        intro h0
        have := h1.2.1 h0
        omega
      have hqu : q = u - 1 := by omega
      subst hr0
      subst hqu
      rfl
    · rw [layer_first] at hx; omega
    · rw [layer_last] at hx; omega
  rw [key x hx, key y hy]

theorem lower_run {d u e : Nat} (hd : 2 ≤ d) (hu : 2 ≤ u) (he : 2 ^ e ≤ d) :
    ∀ (rs : List (Round (u * (d + 1) + 2))) (K : List (Fin (u * (d + 1) + 2))) (t : Nat),
    Run (layered d u) K rs → (∀ x ∈ K, layer d u x ≤ t) →
    (K.filter (isLast d u) = [] ∨ ((∃ a ∈ K, layer d u a = 3 * u - 3) ∧
      ∃ j, t = 3 * u - 3 + j ∧ (K.filter (isLast d u)).length ≤ 2 ^ j)) →
    3 * u + e ≤ t + rs.length + 2 := by
  intro rs
  induction rs with
  | nil =>
    intro K t hrun _ hK
    have hall : ∀ v, v ∈ K := hrun
    have hlen : d + 2 ≤ (K.filter (isLast d u)).length := by
      have h1 : (lastExtra d u :: triple d u (u - 1) (by omega)).Nodup :=
        List.nodup_cons.2 ⟨fun h => by
          obtain ⟨r, hr, e⟩ := mem_triple.1 h
          exact last_ne e.symm, nodup_triple⟩
      have h2 := length_le_of_subset h1 (b := K.filter (isLast d u)) fun x hx => by
        refine List.mem_filter.2 ⟨hall x, isLast_iff.2 ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [layer_last]; omega
        · obtain ⟨r, hr, rfl⟩ := mem_triple.1 hx
          rw [layer_vert]; omega
      rwa [List.length_cons, length_triple] at h2
    rcases hK with h | ⟨_, j, hj, h⟩
    · rw [h] at hlen; simp at hlen
    · have h3 : 2 ^ e < 2 ^ j := by omega
      have h4 : e < j := (Nat.pow_lt_pow_iff_right (by omega)).1 h3
      simp only [List.length_nil]
      omega
  | cons r rs ih =>
    intro K t hrun hlay hK
    obtain ⟨⟨_, hnd, hcalls⟩, hrun'⟩ := hrun
    obtain ⟨hnd1, hnd2⟩ := calls_nodup hnd
    have hcall : ∀ c ∈ r, c.1 ∈ K ∧ c.2 ∉ K ∧ layer d u c.2 ≤ layer d u c.1 + 1 := fun c hc =>
      ⟨(hcalls c hc).1, (hcalls c hc).2.1, (adj_layered.1 (hcalls c hc).2.2).2.2⟩
    have hgoal := ih (K ++ r.map Prod.snd) (t + 1) hrun' (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact Nat.le_succ_of_le (hlay x hx)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        obtain ⟨c1, _, c3⟩ := hcall c hc
        have := hlay _ c1
        omega) ?_
    · simp only [List.length_cons]; omega
    rw [List.filter_append, List.length_append]
    rcases hK with h | ⟨⟨a, haK, hal⟩, j, hj, h⟩
    · -- nobody in the last triple is informed yet
      have hnew : ∀ x ∈ (r.map Prod.snd).filter (isLast d u), layer d u x = 3 * u - 3 := by
        intro x hx
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
        obtain ⟨c1, _, c3⟩ := hcall c hc
        have h3 := isLast_iff.1 h2
        have h4 : ¬ 3 * u - 3 ≤ layer d u c.1 := fun h5 => by
          have : c.1 ∈ K.filter (isLast d u) := List.mem_filter.2 ⟨c1, isLast_iff.2 h5⟩
          rw [h] at this
          exact absurd this (by simp)
        omega
      rw [h]
      cases hq : (r.map Prod.snd).filter (isLast d u) with
      | nil => left; rfl
      | cons a q =>
        right
        have haq : a ∈ (r.map Prod.snd).filter (isLast d u) := by
          rw [hq]; exact List.mem_cons_self ..
        have har := (List.mem_filter.1 haq).1
        have hla := hnew a haq
        have hlt : layer d u a ≤ t + 1 := by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 har
          obtain ⟨c1, _, c3⟩ := hcall c hc
          have := hlay _ c1
          omega
        have hone : ((r.map Prod.snd).filter (isLast d u)).length ≤ [a].length :=
          length_le_of_subset (Nodup.filter _ hnd2) fun x hx =>
            List.mem_singleton.2 (entrance hd hu (hnew x hx) hla)
        rw [hq] at hone
        refine ⟨⟨a, List.mem_append_right _ har, hla⟩, t + 1 - (3 * u - 3), by omega, ?_⟩
        have := Nat.one_le_two_pow (n := t + 1 - (3 * u - 3))
        simp only [List.length_nil, List.length_singleton] at hone ⊢
        omega
    · -- the callers inside the last triple are distinct and were informed before
      right
      refine ⟨⟨a, List.mem_append_left _ haK, hal⟩, j + 1, by omega, ?_⟩
      let q := r.filter (fun c => isLast d u c.2)
      have e1 : (r.map Prod.snd).filter (isLast d u) = q.map Prod.snd := by
        rw [List.filter_map]; rfl
      have e2 : (q.map Prod.fst).length ≤ (K.filter (isLast d u)).length := by
        refine length_le_of_subset (hnd1.sublist (List.Sublist.map _ List.filter_sublist)) ?_
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hc, h2⟩ := List.mem_filter.1 hc
        obtain ⟨c1, c2, c3⟩ := hcall c hc
        refine List.mem_filter.2 ⟨c1, isLast_iff.2 ?_⟩
        have h3 := isLast_iff.1 h2
        have h4 : layer d u c.2 ≠ 3 * u - 3 := fun h5 => c2 (entrance hd hu h5 hal ▸ haK)
        omega
      rw [e1, List.length_map]
      rw [List.length_map] at e2
      rw [Nat.pow_succ]
      omega

/-- The first vertex of the layered graph. -/
def origin (d u : Nat) : Fin (u * (d + 1) + 2) := ⟨0, by omega⟩

theorem layered_slow {d u e : Nat} (hd : 2 ≤ d) (hu : 2 ≤ u) (he : 2 ^ e ≤ d)
    {rs : List (Round (u * (d + 1) + 2))} (h : Broadcast (layered d u) (origin d u) rs) :
    3 * u + e ≤ rs.length + 2 := by
  have h0 : layer d u (origin d u) = 0 := by
    have := layer_vert (d := d) (u := u) (q := 0) (r := 0) (by omega) (Nat.zero_le _)
    simpa [vert, origin] using this
  have := lower_run hd hu he rs [origin d u] 0 h
    (fun x hx => by rw [List.mem_singleton.1 hx, h0]; exact Nat.le_refl _) (Or.inl (by
      have h1 : isLast d u (origin d u) = false := by
        simp only [isLast, h0]
        simp
        omega
      simp [List.filter_cons, h1]))
  omega

end Telephone
