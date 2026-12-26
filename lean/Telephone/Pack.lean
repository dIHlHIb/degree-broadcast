import Telephone.Block
/-!
The plan. The vertices of `H` (all vertices except the centres) are removed from a live set `U`
one piece at a time: a vertex with at most `m - 2` live neighbours alone, otherwise a block of `m`
vertices grown inside `U`, rooted next to the first centre that still has live neighbours, or
anywhere once no centre has any (an external block). If `e` external blocks were removed so far,
put `F = |U| + m * e`. A single vertex or a block at a centre removed at the value `F` is complete
in base round `M - (F - 1) / m`, where `M = N + L + 1`. External blocks run in the rounds
`h + 2, …, h + 1 + L`.
-/
namespace Telephone
variable {n : Nat} {g : Graph n}

theorem step_div {m F : Nat} (hm : 1 ≤ m) (hF : 2 ≤ F) :
    ((F - 1 - 1) / m = (F - 1) / m ∧ (F - 1 - 1) % m + 1 = (F - 1) % m) ∨
    ((F - 1 - 1) / m + 1 = (F - 1) / m ∧ (F - 1 - 1) % m + 1 = m) := by
  have a := Nat.div_add_mod (F - 1) m
  have b := Nat.div_add_mod (F - 1 - 1) m
  have c := Nat.mod_lt (F - 1) hm
  have d := Nat.mod_lt (F - 1 - 1) hm
  by_cases h : (F - 1) % m = 0
  · right
    have hq : 1 ≤ (F - 1) / m := by
      apply Classical.byContradiction
      intro h'
      have : (F - 1) / m = 0 := Nat.eq_zero_of_not_pos h'
      rw [this, h] at a
      omega
    obtain ⟨q, hq⟩ : ∃ q, (F - 1) / m = q + 1 := ⟨(F - 1) / m - 1, by omega⟩
    have e : F - 1 - 1 = (m - 1) + m * q := by
      rw [hq, h, Nat.mul_add] at a
      omega
    have h1 : (F - 1 - 1) / m = q := by
      rw [e, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega)]; omega
    have h2 : (F - 1 - 1) % m = m - 1 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · left
    have e : F - 1 - 1 = ((F - 1) % m - 1) + m * ((F - 1) / m) := by omega
    have h1 : (F - 1 - 1) / m = (F - 1) / m := by
      rw [e, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega)]; omega
    have h2 : (F - 1 - 1) % m = (F - 1) % m - 1 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem block_div {m F : Nat} (hm : 1 ≤ m) (hF : m + 1 ≤ F) :
    (F - m - 1) / m + 1 = (F - 1) / m := by
  have e : F - 1 = (F - m - 1) + m := by omega
  rw [e, Nat.add_div_right _ hm]

theorem count_le {m k F : Nat} (hm : 1 ≤ m) (h : m * k ≤ F) : k ≤ F / m := by
  rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm]; exact h

/-- What the construction uses about the graph. `ctr 0, …, ctr (c - 1)` are the centres. -/
structure Setup (g : Graph n) (H : Fin n → Prop) (ctr : Nat → Fin n) (c m p L N h : Nat) :
    Prop where
  ctrH : ∀ i, i < c → ¬ H (ctr i)
  cpos : 1 ≤ c
  hm : 2 ≤ m
  hmp : m ≤ p
  hL : m ≤ 2 ^ L
  /-- degrees inside `H` -/
  deg : ∀ v, H v → ∃ l : List (Fin n), l.Nodup ∧ (∀ x ∈ l, g.adj v x = true ∧ H x) ∧
    m + p ≤ l.length + 2
  /-- if the first `i` centres have no live neighbour, there is time for a block at centre `i` -/
  loc : ∀ U : List (Fin n), U.Nodup → (∀ x ∈ U, H x) → ∀ i, i < c →
    (∀ j, j < i → ∀ x ∈ U, g.adj (ctr j) x = false) → 3 * i + 1 + (U.length - 1) / m ≤ N
  /-- if no centre has a live neighbour, there is time for an external block -/
  ext : ∀ U : List (Fin n), U.Nodup → (∀ x ∈ U, H x) →
    (∀ j, j < c → ∀ x ∈ U, g.adj (ctr j) x = false) → h + 1 + (U.length - 1) / m ≤ N

/-- The plan for the live set `U`, given the times `τ₀` of the vertices removed before. -/
structure Good (g : Graph n) (H : Fin n → Prop) (ctr : Nat → Fin n) (c m L N h : Nat)
    (U : List (Fin n)) (e : Nat) (τ₀ : Fin n → Nat)
    (τ : Fin n → Nat) (π : Fin n → Fin n) (W : List (Fin n)) : Prop where
  old : ∀ x, H x → x ∉ U → τ x = τ₀ x
  wmem : ∀ w ∈ W, w ∈ U ∧ τ w = h + 1
  call : ∀ v ∈ U, v ∉ W → g.adj (π v) v = true ∧
    ((H (π v) ∧ τ (π v) < τ v) ∨ ∃ i, i < c ∧ π v = ctr i ∧ 3 * i + 2 ≤ τ v)
  inj : ∀ v ∈ U, ∀ w ∈ U, v ∉ W → w ∉ W → π v = π w → τ v = τ w → v = w
  ext : m * (e + W.length) ≤ U.length + m * e
  due : ∀ v ∈ U, τ v + e + W.length ≤ N + L + 1
  late : ∀ b, ∃ X : List (Fin n), X.length ≤ U.length + m * e - m * b ∧
    ∀ w ∈ U, w ∉ W → τ w + b = N + L + 1 → H (π w) → π w ∉ U → π w ∈ X
  after : ∀ w ∈ U, w ∉ W → H (π w) → π w ∉ U → N + L + 1 ≤ τ w + (U.length + m * e - 1) / m
  roots : ∀ w ∈ U, w ∉ W → ¬ H (π w) → N + 1 ≤ τ w + (U.length + m * e - 1) / m

/-- What is known about the vertices removed before. -/
def Before (H : Fin n → Prop) (m L N : Nat) (U : List (Fin n)) (e : Nat) (τ₀ : Fin n → Nat)
    (Y : List (Fin n)) : Prop :=
  U ≠ [] → (∀ x, H x → x ∉ U → τ₀ x + (U.length + m * e - 1) / m ≤ N + L + 1) ∧
    (∀ x, H x → x ∉ U → x ∉ Y → τ₀ x + (U.length + m * e - 1) / m < N + L + 1) ∧
    Y.length + (U.length + m * e - 1) % m + 1 ≤ m

/-- Removing a single vertex. -/
theorem good_single {H : Fin n → Prop} {ctr : Nat → Fin n} {c m p L N h : Nat}
    (S : Setup g H ctr c m p L N h) {U : List (Fin n)} (hU : U.Nodup) (hUH : ∀ x ∈ U, H x)
    {e : Nat} {τ₀ : Fin n → Nat} {Y : List (Fin n)} (hB : Before H m L N U e τ₀ Y)
    (hN : (U.length + m * e - 1) / m ≤ N) {v : Fin n} (hv : v ∈ U)
    (hlow : (U.filter (g.adj v)).length + 2 ≤ m)
    (ih : ∀ τ₁ Y₁, Before H m L N (U.erase v) e τ₁ Y₁ →
      ∃ τ π W, Good g H ctr c m L N h (U.erase v) e τ₁ τ π W) :
    ∃ τ π W, Good g H ctr c m L N h U e τ₀ τ π W := by
  have hm := S.hm
  have hlen := List.length_erase_of_mem hv
  have hpos := List.length_pos_of_mem hv
  have hne : U ≠ [] := List.ne_nil_of_mem hv
  obtain ⟨b1, b2, b3⟩ := hB hne
  have hmem : ∀ x, x ∈ U.erase v ↔ x ≠ v ∧ x ∈ U := fun x => hU.mem_erase_iff
  have hvU : v ∉ U.erase v := fun h => ((hmem v).1 h).1 rfl
  have hF : (U.erase v).length + m * e = U.length + m * e - 1 := by omega
  generalize hFd : U.length + m * e = F at *
  have hF1 : 1 ≤ F := by omega
  let t := N + L + 1 - (F - 1) / m
  have ht : t + (F - 1) / m = N + L + 1 := by simp only [t]; omega
  -- the recursive call
  have hrec : ∃ Y₁, Before H m L N (U.erase v) e (fun x => if x = v then t else τ₀ x) Y₁ := by
    by_cases h0 : U.erase v = []
    · exact ⟨[], fun h => absurd h0 h⟩
    have hF2 : 2 ≤ F := by
      have := List.length_pos_iff.2 h0
      omega
    have hout : ∀ x, x ∉ U.erase v → x ≠ v → x ∉ U := fun x h1 h2 h3 => h1 ((hmem x).2 ⟨h2, h3⟩)
    rcases step_div (by omega : 1 ≤ m) hF2 with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · refine ⟨v :: Y, fun _ => ?_⟩
      rw [hF, d1]
      refine ⟨fun x hx hxU => ?_, fun x hx hxU hxY => ?_, by simp only [List.length_cons]; omega⟩
      · by_cases hxv : x = v
        · simp only [hxv, if_true]; omega
        · simp only [if_neg hxv]; exact b1 x hx (hout x hxU hxv)
      · have hxv : x ≠ v := fun e => hxY (e ▸ List.mem_cons_self ..)
        simp only [if_neg hxv]
        exact b2 x hx (hout x hxU hxv) fun h => hxY (List.mem_cons_of_mem _ h)
    · refine ⟨[], fun _ => ?_⟩
      rw [hF]
      have key : ∀ x, H x → x ∉ U.erase v →
          (if x = v then t else τ₀ x) + (F - 1 - 1) / m < N + L + 1 := by
        intro x hx hxU
        by_cases hxv : x = v
        · simp only [hxv, if_true]; omega
        · simp only [if_neg hxv]
          have := b1 x hx (hout x hxU hxv)
          omega
      exact ⟨fun x hx hxU => Nat.le_of_lt (key x hx hxU), fun x hx hxU _ => key x hx hxU,
        by simp only [List.length_nil]; omega⟩
  obtain ⟨Y₁, hY₁⟩ := hrec
  obtain ⟨τ, π, W, G⟩ := ih _ Y₁ hY₁
  have hτv : τ v = t := by rw [G.old v (hUH v hv) hvU]; simp
  have hτo : ∀ x, H x → x ∉ U → τ x = τ₀ x := fun x hx hxU => by
    have hxv : x ≠ v := fun e => hxU (e ▸ hv)
    rw [G.old x hx fun h => hxU ((hmem x).1 h).2]
    simp [hxv]
  have hvW : v ∉ W := fun h => hvU (G.wmem v h).1
  -- a caller for `v`
  obtain ⟨X, hX1, hX2⟩ := G.late ((F - 1) / m)
  rw [hF] at hX1
  have hdm := Nat.div_add_mod (F - 1) m
  obtain ⟨u, hua, huH, huU, huY, huX⟩ :
      ∃ u, g.adj v u = true ∧ H u ∧ u ∉ U ∧ u ∉ Y ∧ u ∉ X := by
    obtain ⟨l, l1, l2, l3⟩ := S.deg v (hUH v hv)
    have hmp := S.hmp
    obtain ⟨u, hu, hu'⟩ := exists_fresh (b := U.filter (g.adj v) ++ (Y ++ X)) l1 (by
      simp only [List.length_append]; omega)
    simp only [List.mem_append, not_or] at hu'
    exact ⟨u, (l2 u hu).1, (l2 u hu).2, fun h => hu'.1 (List.mem_filter.2 ⟨h, (l2 u hu).1⟩),
      hu'.2.1, hu'.2.2⟩
  have hτu : τ u < t := by
    rw [hτo u huH huU]
    have := b2 u huH huU huY
    omega
  have hsplit : ∀ x ∈ U, x = v ∨ x ∈ U.erase v := fun x hx => by
    by_cases h : x = v
    · exact Or.inl h
    · exact Or.inr ((hmem x).2 ⟨h, hx⟩)
  have hnv : ∀ x ∈ U.erase v, x ≠ v := fun x hx => ((hmem x).1 hx).1
  have hX : ∀ w ∈ U.erase v, w ∉ W → u = π w → t = τ w → False := by
    intro w hw hwW h1 h2
    have h3 : π w ∉ U := h1 ▸ huU
    exact huX (h1 ▸ hX2 w hw hwW (by omega) (h1 ▸ huH) fun h => h3 ((hmem _).1 h).2)
  have hmono : (F - 1 - 1) / m ≤ (F - 1) / m := div_mono m (by omega)
  have hGe := G.ext
  rw [hF] at hGe
  refine ⟨τ, fun x => if x = v then u else π x, W, ⟨hτo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun w hw => ⟨((hmem w).1 (G.wmem w hw).1).2, (G.wmem w hw).2⟩
  · intro x hx hxW
    rcases hsplit x hx with rfl | hx
    · simp only [if_true]
      exact ⟨by rw [g.symm]; exact hua, Or.inl ⟨huH, by omega⟩⟩
    · simp only [if_neg (hnv x hx)]
      exact G.call x hx hxW
  · intro x hx y hy hxW hyW h1 h2
    rcases hsplit x hx with rfl | hx <;> rcases hsplit y hy with rfl | hy
    · rfl
    · simp only [if_true, if_neg (hnv y hy)] at h1
      exact (hX y hy hyW h1 (by omega)).elim
    · simp only [if_true, if_neg (hnv x hx)] at h1
      exact (hX x hx hxW h1.symm (by omega)).elim
    · simp only [if_neg (hnv x hx), if_neg (hnv y hy)] at h1
      exact G.inj x hx y hy hxW hyW h1 h2
  · omega
  · intro x hx
    rcases hsplit x hx with rfl | hx
    · have := count_le (by omega : 1 ≤ m) hGe
      omega
    · exact G.due x hx
  · intro b
    obtain ⟨Z, hZ1, hZ2⟩ := G.late b
    rw [hF] at hZ1
    by_cases hb : b = (F - 1) / m
    · refine ⟨u :: Z, ?_, ?_⟩
      · rw [hb] at hZ1 ⊢
        simp only [List.length_cons]
        omega
      · intro w hw hwW h1 h2 h3
        rcases hsplit w hw with rfl | hw
        · simp
        · simp only [if_neg (hnv w hw)] at h2 h3 ⊢
          exact List.mem_cons_of_mem _ (hZ2 w hw hwW h1 h2 fun h => h3 ((hmem _).1 h).2)
    · refine ⟨Z, by omega, ?_⟩
      intro w hw hwW h1 h2 h3
      rcases hsplit w hw with rfl | hw
      · omega
      · simp only [if_neg (hnv w hw)] at h2 h3 ⊢
        exact hZ2 w hw hwW h1 h2 fun h => h3 ((hmem _).1 h).2
  · intro w hw hwW h2 h3
    rw [hFd]
    rcases hsplit w hw with rfl | hw
    · omega
    · simp only [if_neg (hnv w hw)] at h2 h3
      have := G.after w hw hwW h2 fun h => h3 ((hmem _).1 h).2
      rw [hF] at this
      omega
  · intro w hw hwW h2
    rw [hFd]
    rcases hsplit w hw with rfl | hw
    · simp only [if_true] at h2; exact absurd huH h2
    · simp only [if_neg (hnv w hw)] at h2
      have := G.roots w hw hwW h2
      rw [hF] at this
      omega

end Telephone
