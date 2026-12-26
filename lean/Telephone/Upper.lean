import Telephone.Plan
import Telephone.Forward
/-!
The centres on a longest shortest path, the count of vertices, and the upper bound.
-/
namespace Telephone
variable {n : Nat} {g : Graph n} {s : Fin n} {dep : Fin n → Nat} {par : Fin n → Fin n}

/-- The time for a block next to centre `i`. -/
theorem arith_loc {n d c i u : Nat} (hd : 3 ≤ d) (hi : i + 1 ≤ c) (h1 : u + c + i * d ≤ n)
    (h2 : c * (d + 1) ≤ n) : 3 * i + 1 + (u - 1) / ((d + 1) / 2) ≤ 3 * n / (d + 1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h3 : (i + 1) * (d + 1) ≤ n := Nat.le_trans (Nat.mul_le_mul_right _ hi) h2
  have hm := Nat.div_mul_le_self (u - 1) ((d + 1) / 2)
  generalize (u - 1) / ((d + 1) / 2) = b at *
  have e1 : (3 * i + 1 + b) * (d + 1) = 3 * (i * d) + 3 * i + d + 1 + b * d + b := by
    have x1 : i * (d + 1) = i * d + i := Nat.mul_succ i d
    have x2 : b * (d + 1) = b * d + b := Nat.mul_succ b d
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, x1, x2]; omega
  have e2 : (i + 1) * (d + 1) = i * d + i + d + 1 := by
    rw [Nat.add_mul, Nat.mul_add]; omega
  rw [e1]
  rw [e2] at h3
  by_cases hb : b ≤ 2
  · have : b * d ≤ 2 * d := Nat.mul_le_mul_right _ hb
    omega
  · obtain ⟨x, rfl⟩ : ∃ x, b = x + 3 := ⟨b - 3, by omega⟩
    have h4 : (x + 3) * d ≤ 2 * ((x + 3) * ((d + 1) / 2)) := by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have h5 : x * 3 ≤ x * d := Nat.mul_le_mul_left _ hd
    have h6 : (x + 3) * d = x * d + 3 * d := Nat.add_mul ..
    have h7 : 1 * 1 ≤ (x + 3) * ((d + 1) / 2) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- The time for an external block. -/
theorem arith_ext {n d c h u : Nat} (hd : 3 ≤ d) (hh : h + 1 ≤ 3 * c) (h1 : u + c + c * d ≤ n) :
    h + 1 + (u - 1) / ((d + 1) / 2) ≤ 3 * n / (d + 1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hm := Nat.div_mul_le_self (u - 1) ((d + 1) / 2)
  generalize (u - 1) / ((d + 1) / 2) = b at *
  have e1 : (h + 1 + b) * (d + 1) ≤ (3 * c + b) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
  have e2 : (3 * c + b) * (d + 1) = 3 * (c * d) + 3 * c + b * (d + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  have h4 : b * (d + 1) ≤ 3 * (b * ((d + 1) / 2)) := by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Neighbours differ by at most one in their distance from `s`. -/
theorem Dist.near (D : Dist g s dep par) {u v : Fin n} (h : g.adj u v = true) :
    dep v ≤ dep u + 1 ∧ dep u ≤ dep v + 1 :=
  ⟨D.edge u v h, D.edge v u (by rw [g.symm]; exact h)⟩

/-- Live vertices, centres and the neighbourhoods of the first `i` centres are disjoint. -/
theorem count_bound (D : Dist g s dep par) {d : Nat} (hd : ∀ v, d ≤ degree g v)
    {ctr : Nat → Fin n} {c : Nat} (hc : ∀ i, i < c → dep (ctr i) = 3 * i)
    {U : List (Fin n)} (hU : U.Nodup) (hUH : ∀ x ∈ U, ∀ i, i < c → x ≠ ctr i) :
    ∀ i, i ≤ c → (∀ j, j < i → ∀ x ∈ U, g.adj (ctr j) x = false) → U.length + c + i * d ≤ n := by
  have hbase : ∀ k, k ≤ c → ∃ Z : List (Fin n), Z.Nodup ∧ U.length + k ≤ Z.length ∧
      ∀ x ∈ Z, x ∈ U ∨ ∃ j, j < k ∧ x = ctr j := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨U, hU, by omega, fun x hx => Or.inl hx⟩
    | succ k ih =>
      intro hk
      obtain ⟨Z, z1, z2, z3⟩ := ih (by omega)
      refine ⟨ctr k :: Z, List.nodup_cons.2 ⟨fun h => ?_, z1⟩,
        by simp only [List.length_cons]; omega, ?_⟩
      · rcases z3 _ h with h | ⟨j, hj, e⟩
        · exact hUH _ h k (by omega) rfl
        · have a := hc k (by omega)
          have b := hc j (by omega)
          rw [e] at a
          omega
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr ⟨k, by omega, rfl⟩
        · rcases z3 x hx with h | ⟨j, hj, e⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, by omega, e⟩
  have hall : ∀ i, i ≤ c → (∀ j, j < i → ∀ x ∈ U, g.adj (ctr j) x = false) →
      ∃ Z : List (Fin n), Z.Nodup ∧ U.length + c + i * d ≤ Z.length ∧
      ∀ x ∈ Z, x ∈ U ∨ (∃ j, j < c ∧ x = ctr j) ∨ ∃ j, j < i ∧ g.adj (ctr j) x = true := by
    intro i
    induction i with
    | zero =>
      intro _ _
      obtain ⟨Z, z1, z2, z3⟩ := hbase c (Nat.le_refl _)
      refine ⟨Z, z1, by omega, fun x hx => ?_⟩
      rcases z3 x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    | succ i ih =>
      intro hi hex
      obtain ⟨Z, z1, z2, z3⟩ := ih (by omega) fun j hj => hex j (by omega)
      have hdi := hd (ctr i)
      unfold degree at hdi
      refine ⟨Z ++ (vertices n).filter (g.adj (ctr i)),
        nodup_append z1 (Nodup.filter _ (nodup_vertices n)) ?_, ?_, ?_⟩
      · intro x hx hx'
        have ha := (List.mem_filter.1 hx').2
        have e0 := hc i (by omega)
        have e1 := D.near ha
        rcases z3 x hx with h | ⟨j, hj, e⟩ | ⟨j, hj, e⟩
        · rw [hex i (by omega) x h] at ha
          exact absurd ha (by simp)
        · have e2 := hc j hj
          rw [e] at e1 ha
          have : j = i := by omega
          rw [this, g.loopless] at ha
          exact absurd ha (by simp)
        · have e2 := hc j (by omega)
          have e3 := D.near e
          omega
      · rw [List.length_append, Nat.add_mul]
        omega
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · rcases z3 x hx with h | h | ⟨j, hj, e⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨j, by omega, e⟩)
        · exact Or.inr (Or.inr ⟨i, by omega, (List.mem_filter.1 hx).2⟩)
  intro i hi hex
  obtain ⟨Z, z1, z2, _⟩ := hall i hi hex
  have := nodup_length_le z1
  omega

theorem within_bound (hc : Connected g) (s : Fin n) {d : Nat} (hd : ∀ v, d ≤ degree g v)
    (hd3 : 3 ≤ d) : Within g (3 * n / (d + 1) + ceilLog2 d) [s] := by
  classical
  obtain ⟨dep, par, D⟩ := exists_dist hc s
  obtain ⟨z, _, hz⟩ := exists_max dep (List.ne_nil_of_mem (mem_vertices s))
  have hmax : ∀ v, dep v ≤ dep z := fun v => hz v (mem_vertices v)
  generalize hh : dep z = h at hmax
  let c := h / 3 + 1
  let ctr : Nat → Fin n := fun i => anc par (h - 3 * i) z
  have hctr : ∀ i, i < c → dep (ctr i) = 3 * i := fun i hi => by
    have h1 : i < h / 3 + 1 := hi
    have h2 := dep_anc D z (h - 3 * i) (by omega)
    have h3 : dep (ctr i) + (h - 3 * i) = dep z := h2
    omega
  have hc3 : h + 1 ≤ 3 * c := by
    have : c = h / 3 + 1 := rfl
    omega
  let H : Fin n → Prop := fun v => ∀ i, i < c → v ≠ ctr i
  have hcD : c * (d + 1) ≤ n := by
    have := count_bound D hd hctr (U := []) List.nodup_nil (by simp) c (Nat.le_refl _) (by simp)
    rw [Nat.mul_add]
    simp only [List.length_nil] at this
    omega
  let L := ceilLog2 d - 1
  obtain ⟨l1, _⟩ := ceilLog2_spec d
  have hL1 : ceilLog2 d = L + 1 := by
    have : ceilLog2 d ≠ 0 := fun e => by rw [e] at l1; omega
    show ceilLog2 d = ceilLog2 d - 1 + 1
    omega
  rw [hL1] at l1 ⊢
  rw [Nat.pow_succ] at l1
  have S : Setup g H ctr c ((d + 1) / 2) (d + 1 - (d + 1) / 2) L (3 * n / (d + 1)) h := by
    refine ⟨fun i hi h => h i hi rfl, Nat.succ_le_succ (Nat.zero_le _), by omega, by omega,
      by omega, ?_, ?_, ?_⟩
    · intro v hv
      let l := (vertices n).filter (g.adj v)
      have hl : l.Nodup := Nodup.filter _ (nodup_vertices n)
      have hlen : d ≤ l.length := hd v
      refine ⟨l.filter (fun x => decide (H x)), Nodup.filter _ hl, fun x hx => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := mem_filter'.1 hx
        exact ⟨(List.mem_filter.1 h1).2, h2⟩
      · -- at most one centre is adjacent to `v`
        have hsp := length_filter_split (fun x => decide (H x)) l
        have hone : (l.filter fun x => !decide (H x)).length ≤ 1 := by
          have hin : ∀ x ∈ l.filter (fun x => !decide (H x)),
              g.adj v x = true ∧ ∃ i, i < c ∧ x = ctr i := by
            intro x hx
            obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
            refine ⟨(List.mem_filter.1 h1).2, ?_⟩
            have h3 : ¬ H x := by simpa using h2
            apply Classical.byContradiction
            intro h4
            exact h3 fun i hi e => h4 ⟨i, hi, e⟩
          cases hq : l.filter (fun x => !decide (H x)) with
          | nil => simp
          | cons a q =>
            rw [← hq]
            refine length_le_of_subset (b := [a]) (Nodup.filter _ hl) fun x hx => ?_
            obtain ⟨a1, i, hi, rfl⟩ := hin a (by rw [hq]; exact List.mem_cons_self ..)
            obtain ⟨x1, j, hj, rfl⟩ := hin x hx
            have e1 := D.near a1
            have e2 := D.near x1
            have e3 := hctr i hi
            have e4 := hctr j hj
            have : j = i := by omega
            rw [this]; exact List.mem_singleton.2 rfl
        omega
    · intro U hU hUH i hi hex
      exact arith_loc hd3 hi (count_bound D hd hctr hU hUH i (by omega) hex) hcD
    · intro U hU hUH hex
      exact arith_ext hd3 hc3 (count_bound D hd hctr hU hUH c (Nat.le_refl _) hex)
  have hN : 3 * c ≤ 3 * n / (d + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hcD
  have hmemU : ∀ x, x ∈ (vertices n).filter (fun x => decide (H x)) ↔ H x := fun x =>
    ⟨fun h => (mem_filter'.1 h).2, fun h => mem_filter'.2 ⟨mem_vertices x, h⟩⟩
  obtain ⟨τ, π, W, G⟩ := exists_good S _ ((vertices n).filter (fun x => decide (H x)))
    (Nat.le_refl _) (Nodup.filter _ (nodup_vertices n)) (fun x hx => (hmemU x).1 hx) 0
    (fun _ => 0) [] (fun h => absurd h (Nat.lt_irrefl _)) (fun _ =>
      ⟨fun x hx h => absurd ((hmemU x).2 hx) h, fun x hx h => absurd ((hmemU x).2 hx) h, by
        have := Nat.mod_lt (((vertices n).filter (fun x => decide (H x))).length
          + (d + 1) / 2 * 0 - 1) (by omega : 0 < (d + 1) / 2)
        simp only [List.length_nil]
        omega⟩)
  obtain ⟨R, slot, X, F, f1, f2, f3⟩ := exists_fwd D z W
  have hWlen : h + W.length ≤ 3 * n / (d + 1) + L + 1 := by
    cases hW : W with
    | nil => simp only [List.length_nil]; omega
    | cons w W' =>
      have h1 := G.wmem w (by rw [hW]; exact List.mem_cons_self ..)
      have h2 := G.due w h1.1
      rw [← hW]
      omega
  have := execute D F H (fun v => v ∈ W) τ π h (3 * n / (d + 1) + L + 1 - W.length) hmax
    (by omega) (fun v hv => by
      apply Classical.byContradiction
      intro h1
      apply hv
      intro i hi e
      apply h1
      rw [e]
      exact f1 _ (by omega))
    (fun v hv => by have := G.due v ((hmemU v).2 hv); omega)
    (fun v _ hw => ⟨f2 v hw, (G.wmem v hw).2⟩)
    (fun v hv hw => by
      obtain ⟨h1, h2⟩ := G.call v ((hmemU v).2 hv) hw
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | ⟨i, hi, e, h2⟩
      · exact Or.inl h2
      · refine Or.inr ⟨fun h3 => h3 i hi e, ?_⟩
        rw [e, hctr i hi]; exact h2)
    (fun v w hv hw => G.inj v ((hmemU v).2 hv) w ((hmemU w).2 hw))
  exact this.mono (by omega)

end Telephone
