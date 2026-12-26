import Telephone.Exec
/-!
The layered graph showing that the coefficient 3 is needed. There are `3 * u` layers of sizes
`1, d, 1, 1, d - 1, 1, …, 1, d - 1, 1, 1, d, 1`, and two vertices are adjacent when their layers
are equal or consecutive.

Labels: the triple number `q < u` holds `q * (d + 1) + r` with `r ≤ d`, where `r = 0` is the first
layer of the triple, `r = d` the last and the others the middle one. The label `u * (d + 1)` is one
more vertex in the middle of the first triple, the label `u * (d + 1) + 1` one in the last triple.
-/
namespace Telephone

/-- The layer of the label `x`. -/
def layer (d u x : Nat) : Nat :=
  if x = u * (d + 1) then 1
  else if x = u * (d + 1) + 1 then 3 * u - 2
  else 3 * (x / (d + 1)) +
    (if x % (d + 1) = 0 then 0 else if x % (d + 1) = d then 2 else 1)

/-- The layered graph. -/
def layered (d u : Nat) : Graph (u * (d + 1) + 2) where
  adj x y := decide (x ≠ y ∧ layer d u x ≤ layer d u y + 1 ∧ layer d u y ≤ layer d u x + 1)
  symm x y := by
    rw [decide_eq_decide]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨fun e => a e.symm, c, b⟩
  loopless x := by simp

theorem adj_layered {d u : Nat} {x y : Fin (u * (d + 1) + 2)} :
    (layered d u).adj x y = true ↔
      x ≠ y ∧ layer d u x ≤ layer d u y + 1 ∧ layer d u y ≤ layer d u x + 1 := by
  simp [layered]

theorem layer_pos {d u q r : Nat} (hq : q < u) (hr : r ≤ d) :
    layer d u (q * (d + 1) + r) = 3 * q + (if r = 0 then 0 else if r = d then 2 else 1) := by
  have h1 : (q + 1) * (d + 1) ≤ u * (d + 1) := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at h1
  have h2 : (q * (d + 1) + r) / (d + 1) = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
  have h3 : (q * (d + 1) + r) % (d + 1) = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  unfold layer
  rw [if_neg (by omega), if_neg (by omega), h2, h3]

theorem pos_lt {d u q r : Nat} (hq : q < u) (hr : r ≤ d) :
    q * (d + 1) + r < u * (d + 1) := by
  have h1 : (q + 1) * (d + 1) ≤ u * (d + 1) := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at h1
  omega

/-- The vertex `r` of the triple `q`. -/
def vert (d u q r : Nat) (hq : q < u) (hr : r ≤ d) : Fin (u * (d + 1) + 2) :=
  ⟨q * (d + 1) + r, Nat.lt_of_lt_of_le (pos_lt hq hr) (Nat.le_add_right ..)⟩

/-- One of the two additional vertices. -/
def firstExtra (d u : Nat) : Fin (u * (d + 1) + 2) := ⟨u * (d + 1), by omega⟩
def lastExtra (d u : Nat) : Fin (u * (d + 1) + 2) := ⟨u * (d + 1) + 1, by omega⟩

theorem layer_vert {d u q r : Nat} (hq : q < u) (hr : r ≤ d) :
    layer d u (vert d u q r hq hr) = 3 * q + (if r = 0 then 0 else if r = d then 2 else 1) :=
  layer_pos hq hr

theorem layer_first (d u : Nat) : layer d u (firstExtra d u) = 1 := by simp [layer, firstExtra]
theorem layer_last (d u : Nat) : layer d u (lastExtra d u) = 3 * u - 2 := by
  simp [layer, lastExtra]

/-- Every vertex is one of these. -/
theorem vert_cases {d u : Nat} (x : Fin (u * (d + 1) + 2)) :
    (∃ q r hq hr, x = vert d u q r hq hr) ∨ x = firstExtra d u ∨ x = lastExtra d u := by
  by_cases h1 : x.val = u * (d + 1)
  · exact Or.inr (Or.inl (Fin.ext h1))
  by_cases h2 : x.val = u * (d + 1) + 1
  · exact Or.inr (Or.inr (Fin.ext h2))
  left
  have hx := x.isLt
  have hq : x.val / (d + 1) < u := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hr := Nat.mod_lt x.val (by omega : 0 < d + 1)
  refine ⟨x.val / (d + 1), x.val % (d + 1), hq, by omega, Fin.ext ?_⟩
  show x.val = x.val / (d + 1) * (d + 1) + x.val % (d + 1)
  rw [Nat.mul_comm (x.val / (d + 1))]
  exact (Nat.div_add_mod ..).symm

theorem vert_inj {d u q r q' r' : Nat} {hq hr hq' hr'}
    (h : vert d u q r hq hr = vert d u q' r' hq' hr') : q = q' ∧ r = r' := by
  have h0 : q * (d + 1) + r = q' * (d + 1) + r' := congrArg Fin.val h
  have a := congrArg (· / (d + 1)) h0
  have b := congrArg (· % (d + 1)) h0
  simp only [Nat.mul_comm _ (d + 1), Nat.mul_add_div (by omega : d + 1 > 0),
    Nat.mul_add_mod, Nat.div_eq_of_lt (by omega : r < d + 1), Nat.div_eq_of_lt (by omega : r' < d + 1),
    Nat.mod_eq_of_lt (by omega : r < d + 1), Nat.mod_eq_of_lt (by omega : r' < d + 1)] at a b
  exact ⟨by omega, b⟩

/-- All vertices of the triple `q`, without the two additional ones. -/
def triple (d u q : Nat) (hq : q < u) : List (Fin (u * (d + 1) + 2)) :=
  List.ofFn (fun r : Fin (d + 1) => vert d u q r.val hq (by omega))

theorem mem_triple {d u q : Nat} {hq : q < u} {x} :
    x ∈ triple d u q hq ↔ ∃ r hr, x = vert d u q r hq hr := by
  unfold triple
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r.val, by omega, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, by omega⟩, rfl⟩

theorem length_triple {d u q : Nat} {hq : q < u} : (triple d u q hq).length = d + 1 := by
  simp [triple]

theorem nodup_triple {d u q : Nat} {hq : q < u} : (triple d u q hq).Nodup := by
  unfold triple List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij h
  simp only [List.getElem_ofFn] at h
  have := (vert_inj h).2
  omega

theorem first_ne {d u q r : Nat} {hq hr} : vert d u q r hq hr ≠ firstExtra d u := fun h => by
  have h0 : q * (d + 1) + r = u * (d + 1) := congrArg Fin.val h
  have := pos_lt hq hr
  omega
theorem last_ne {d u q r : Nat} {hq hr} : vert d u q r hq hr ≠ lastExtra d u := fun h => by
  have h0 : q * (d + 1) + r = u * (d + 1) + 1 := congrArg Fin.val h
  have := pos_lt hq hr
  omega

/-- A list of `d` neighbours shows that the degree is at least `d`. -/
theorem degree_ge {n : Nat} {g : Graph n} {v : Fin n} {l : List (Fin n)} (hl : l.Nodup)
    (h : ∀ x ∈ l, g.adj v x = true) : l.length ≤ degree g v :=
  length_le_of_subset hl fun x hx => List.mem_filter.2 ⟨mem_vertices x, h x hx⟩

/-- The value of the piece in brackets in `layer`. -/
theorem piece {d r : Nat} : (if r = 0 then 0 else if r = d then 2 else 1) ≤ 2 ∧
    (r ≠ 0 → 1 ≤ (if r = 0 then 0 else if r = d then 2 else 1)) ∧
    (r ≠ d → (if r = 0 then 0 else if r = d then 2 else 1) ≤ 1) := by
  split
  · omega
  · split <;> omega

theorem minDegree_layered {d u : Nat} (hd : 2 ≤ d) (hu : 2 ≤ u) : MinDegree (layered d u) d := by
  -- a vertex that sees `d + 1` vertices including itself has degree at least `d`
  have big : ∀ (v : Fin (u * (d + 1) + 2)) (l : List (Fin (u * (d + 1) + 2))), l.Nodup →
      d + 1 ≤ l.length → (∀ x ∈ l, layer d u v ≤ layer d u x + 1 ∧ layer d u x ≤ layer d u v + 1) →
      d ≤ degree (layered d u) v := by
    intro v l hl h1 h2
    have h3 := degree_ge (g := layered d u) (v := v) (hl.erase v) fun x hx => by
      have hx' := hl.mem_erase_iff.1 hx
      exact adj_layered.2 ⟨fun e => hx'.1 e.symm, h2 x hx'.2⟩
    have h4 := List.le_length_erase (a := v) (l := l)
    omega
  have hd0 : d ≠ 0 := by omega
  -- the triple of a vertex, with a replacement `y` for the member `r₀` at the far end
  have swap : ∀ q (hq : q < u) r₀ (hr₀ : r₀ ≤ d) (y : Fin (u * (d + 1) + 2)),
      (∀ r hr, y ≠ vert d u q r hq hr) → ∀ v : Fin (u * (d + 1) + 2),
      (layer d u v ≤ layer d u y + 1 ∧ layer d u y ≤ layer d u v + 1) →
      (∀ r hr, r ≠ r₀ → layer d u v ≤ layer d u (vert d u q r hq hr) + 1 ∧
        layer d u (vert d u q r hq hr) ≤ layer d u v + 1) → d ≤ degree (layered d u) v := by
    intro q hq r₀ hr₀ y hy v h1 h2
    have hm : vert d u q r₀ hq hr₀ ∈ triple d u q hq := mem_triple.2 ⟨r₀, hr₀, rfl⟩
    refine big v (y :: (triple d u q hq).erase (vert d u q r₀ hq hr₀)) ?_ ?_ ?_
    · refine List.nodup_cons.2 ⟨fun h => ?_, nodup_triple.erase _⟩
      obtain ⟨r, hr, e⟩ := mem_triple.1 (List.mem_of_mem_erase h)
      exact hy r hr e
    · rw [List.length_cons, List.length_erase_of_mem hm, length_triple]; omega
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · obtain ⟨h3, h4⟩ := nodup_triple.mem_erase_iff.1 hx
        obtain ⟨r, hr, rfl⟩ := mem_triple.1 h4
        exact h2 r hr fun e => h3 (by subst e; rfl)
  constructor
  · intro v
    rcases vert_cases v with ⟨q, r, hq, hr, rfl⟩ | rfl | rfl
    · by_cases h0 : r = 0
      · subst h0
        have hv := layer_vert (r := 0) hq (Nat.zero_le d)
        simp only [if_true] at hv
        by_cases hq0 : q = 0
        · subst hq0
          refine swap 0 hq d (Nat.le_refl _) (firstExtra d u) (fun r hr e => first_ne e.symm) _ ?_ ?_
          · rw [hv, layer_first]; omega
          · intro r hr hrd
            rw [hv, layer_vert]
            have := (piece (d := d) (r := r)).2.2 hrd
            omega
        · refine swap q hq d (Nat.le_refl _) (vert d u (q - 1) d (by omega) (Nat.le_refl _))
            (fun r hr e => by have := (vert_inj e).1; omega) _ ?_ ?_
          · rw [hv, layer_vert]; simp only [if_neg hd0, if_true]; omega
          · intro r hr hrd
            rw [hv, layer_vert]
            have := (piece (d := d) (r := r)).2.2 hrd
            omega
      · by_cases h1 : r = d
        · subst h1
          have hv := layer_vert hq (Nat.le_refl r)
          simp only [if_neg h0, if_true] at hv
          by_cases hq1 : q = u - 1
          · refine swap q hq 0 (Nat.zero_le _) (lastExtra r u) (fun r hr e => last_ne e.symm) _ ?_ ?_
            · rw [hv, layer_last]; omega
            · intro r' hr hrd
              rw [hv, layer_vert]
              have := (piece (d := r) (r := r')).2.1 hrd
              have := (piece (d := r) (r := r')).1
              omega
          · refine swap q hq 0 (Nat.zero_le _) (vert r u (q + 1) 0 (by omega) (Nat.zero_le _))
              (fun r hr e => by have := (vert_inj e).1; omega) _ ?_ ?_
            · rw [hv, layer_vert]; simp only [if_true]; omega
            · intro r' hr hrd
              rw [hv, layer_vert]
              have := (piece (d := r) (r := r')).2.1 hrd
              have := (piece (d := r) (r := r')).1
              omega
        · have hv := layer_vert hq hr
          simp only [if_neg h0, if_neg h1] at hv
          refine big _ (triple d u q hq) nodup_triple (by rw [length_triple]; omega) ?_
          intro x hx
          obtain ⟨r', hr', rfl⟩ := mem_triple.1 hx
          rw [hv, layer_vert]
          have := (piece (d := d) (r := r')).1
          omega
    · refine big _ (triple d u 0 (by omega)) nodup_triple (by rw [length_triple]; omega) ?_
      intro x hx
      obtain ⟨r', hr', rfl⟩ := mem_triple.1 hx
      rw [layer_first, layer_vert]
      have := (piece (d := d) (r := r')).1
      omega
    · refine big _ (triple d u (u - 1) (by omega)) nodup_triple (by rw [length_triple]; omega) ?_
      intro x hx
      obtain ⟨r', hr', rfl⟩ := mem_triple.1 hx
      rw [layer_last, layer_vert]
      have := (piece (d := d) (r := r')).1
      omega
  · -- the vertex 0 has exactly `d` neighbours
    have h0 : 0 < u := by omega
    refine ⟨vert d u 0 0 h0 (Nat.zero_le _), Nat.le_antisymm ?_ ?_⟩
    · have hm : vert d u 0 0 h0 (Nat.zero_le _) ∈ triple d u 0 h0 := mem_triple.2 ⟨0, _, rfl⟩
      have hm' : vert d u 0 d h0 (Nat.le_refl _) ∈
          (triple d u 0 h0).erase (vert d u 0 0 h0 (Nat.zero_le _)) :=
        nodup_triple.mem_erase_iff.2 ⟨fun e => hd0 (vert_inj e).2, mem_triple.2 ⟨d, _, rfl⟩⟩
      have hlen : (firstExtra d u :: ((triple d u 0 h0).erase (vert d u 0 0 h0 (Nat.zero_le _))).erase
          (vert d u 0 d h0 (Nat.le_refl _))).length = d := by
        rw [List.length_cons, List.length_erase_of_mem hm', List.length_erase_of_mem hm,
          length_triple]
        omega
      have hsub : degree (layered d u) (vert d u 0 0 h0 (Nat.zero_le _)) ≤ _ :=
        length_le_of_subset (Nodup.filter _ (nodup_vertices _))
          (b := firstExtra d u :: ((triple d u 0 h0).erase (vert d u 0 0 h0 (Nat.zero_le _))).erase
            (vert d u 0 d h0 (Nat.le_refl _))) (by
          intro x hx
          obtain ⟨a1, a2, a3⟩ := adj_layered.1 (List.mem_filter.1 hx).2
          rw [layer_vert] at a2 a3
          simp only [if_true] at a2 a3
          rcases vert_cases x with ⟨q, r, hq, hr, rfl⟩ | rfl | rfl
          · rw [layer_vert] at a3
            have hq0 : q = 0 := by omega
            subst hq0
            refine List.mem_cons_of_mem _ ((nodup_triple.erase _).mem_erase_iff.2
              ⟨fun e => ?_, nodup_triple.mem_erase_iff.2 ⟨fun e => a1 e.symm,
                mem_triple.2 ⟨r, hr, rfl⟩⟩⟩)
            have := (vert_inj e).2
            subst this
            simp only [if_neg hd0, if_true] at a3
            omega
          · exact List.mem_cons_self ..
          · rw [layer_last] at a3; omega)
      omega
    · have := big (vert d u 0 0 h0 (Nat.zero_le _))
      refine swap 0 h0 d (Nat.le_refl _) (firstExtra d u) (fun r hr e => first_ne e.symm) _ ?_ ?_
      · rw [layer_vert, layer_first]; simp
      · intro r hr hrd
        rw [layer_vert, layer_vert]
        have := (piece (d := d) (r := r)).2.2 hrd
        simp only [if_true]
        omega

theorem Walk.trans {n : Nat} {g : Graph n} {a b c : Fin n} {k l : Nat} (h1 : Walk g a k b)
    (h2 : Walk g b l c) : Walk g a (k + l) c := by
  induction h2 with
  | nil => exact h1
  | step _ ha ih => exact ih.step ha

theorem Walk.symm {n : Nat} {g : Graph n} {a b : Fin n} {k : Nat} (h : Walk g a k b) :
    ∃ l, Walk g b l a := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | @step k v w _ ha ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨1 + l, Walk.trans (Walk.nil.step (by rw [g.symm]; exact ha)) hl⟩

theorem layer_lt {d u : Nat} (hu : 2 ≤ u) (x : Fin (u * (d + 1) + 2)) : layer d u x < 3 * u := by
  rcases vert_cases x with ⟨q, r, hq, hr, rfl⟩ | rfl | rfl
  · rw [layer_vert]
    have := (piece (d := d) (r := r)).1
    omega
  · rw [layer_first]; omega
  · rw [layer_last]; omega

theorem exists_layer {d u : Nat} (hd : 2 ≤ d) {j : Nat} (hj : j < 3 * u) :
    ∃ x : Fin (u * (d + 1) + 2), layer d u x = j := by
  have h : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h with h | h | h
  · exact ⟨vert d u (j / 3) 0 (by omega) (Nat.zero_le _), by rw [layer_vert]; simp; omega⟩
  · refine ⟨vert d u (j / 3) 1 (by omega) (by omega), ?_⟩
    rw [layer_vert, if_neg (by omega), if_neg (by omega)]; omega
  · refine ⟨vert d u (j / 3) d (by omega) (Nat.le_refl _), ?_⟩
    rw [layer_vert, if_neg (by omega), if_pos rfl]; omega

theorem connected_layered {d u : Nat} (hd : 2 ≤ d) (hu : 2 ≤ u) : Connected (layered d u) := by
  have down : ∀ j, ∀ x : Fin (u * (d + 1) + 2), layer d u x = j →
      ∀ y : Fin (u * (d + 1) + 2), layer d u y = 0 →
      ∃ k, Walk (layered d u) x k y := by
    intro j
    induction j with
    | zero =>
      intro x hx y hy
      by_cases h : x = y
      · subst h; exact ⟨0, .nil⟩
      · exact ⟨1, Walk.nil.step (adj_layered.2 ⟨h, by omega, by omega⟩)⟩
    | succ j ih =>
      intro x hx y hy
      have hlt := layer_lt hu x
      obtain ⟨z, hz⟩ := exists_layer (u := u) hd (by omega : j < 3 * u)
      obtain ⟨k, hk⟩ := ih z hz y hy
      refine ⟨1 + k, Walk.trans (Walk.nil.step (adj_layered.2 ⟨?_, by omega, by omega⟩)) hk⟩
      intro e; rw [e] at hx; omega
  obtain ⟨o, ho⟩ := exists_layer (u := u) hd (by omega : 0 < 3 * u)
  intro x y
  obtain ⟨k, hk⟩ := down _ x rfl o ho
  obtain ⟨l, hl⟩ := down _ y rfl o ho
  obtain ⟨l', hl'⟩ := hl.symm
  exact ⟨k + l', hk.trans hl'⟩

end Telephone
