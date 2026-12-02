import OMAStatements.S_arxiv_2203_00163

open OMA.S_arxiv_2203_00163 (interaction)

private noncomputable def regularAngle {N : ℕ} (i : Fin N) : ℝ :=
  (2 * (i.val : ℝ) + 1 - (N : ℝ)) * Real.pi / (N : ℝ)

private noncomputable def alternatingMass {N : ℕ} (i : Fin N) : ℝ :=
  if i.val % 2 = 0 then 1 else 2

private theorem interaction_neg (s t : ℝ) : interaction s (-t) = -interaction s t := by
  simp only [interaction, Real.sin_neg, Real.cos_neg, neg_mul]

private theorem interaction_periodic (s : ℝ) : Function.Periodic (interaction s) (2 * Real.pi) := by
  intro t
  simp only [interaction, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem regularAngle_strictMono {N : ℕ} (hN : 0 < (N : ℝ)) :
    StrictMono (@regularAngle N) := by
  intro i j hij
  have hval : i.val < j.val := hij
  have hvalR : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hval
  unfold regularAngle
  apply div_lt_div_of_pos_right _ hN
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  linarith

private theorem regularAngle_mem {N : ℕ} (hN : 0 < (N : ℝ)) (i : Fin N) :
    regularAngle i ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hi : (i.val : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ N from Nat.succ_le_of_lt i.isLt)
  have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  change -Real.pi < regularAngle i ∧ regularAngle i < Real.pi
  unfold regularAngle
  constructor
  · apply (lt_div_iff₀ hN).2
    calc
      -Real.pi * (N : ℝ) = (-(N : ℝ)) * Real.pi := by ring
      _ < _ := mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  · apply (div_lt_iff₀ hN).2
    calc
      _ < (N : ℝ) * Real.pi := mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
      _ = Real.pi * (N : ℝ) := by ring

private theorem rev_val_add {N : ℕ} (i : Fin N) : i.rev.val + i.val + 1 = N := by
  have hi := i.isLt
  simp only [Fin.val_rev]
  omega

private theorem regularAngle_rev {N : ℕ} (hEven : Even N) (i : Fin N) :
    regularAngle i.rev = -regularAngle i ∧ i.rev ≠ i := by
  have hrevNat := rev_val_add i
  constructor
  · have hrev : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast hrevNat
    have hnum : 2 * (i.rev.val : ℝ) + 1 - (N : ℝ) =
        -(2 * (i.val : ℝ) + 1 - (N : ℝ)) := by linarith
    simp only [regularAngle, hnum, neg_mul, neg_div]
  · intro h
    rcases hEven with ⟨k, hk⟩
    have hh : i.rev.val = i.val := congrArg Fin.val h
    omega

private theorem alternatingMass_pos {N : ℕ} (i : Fin N) : 0 < alternatingMass i := by
  unfold alternatingMass
  split <;> norm_num

private theorem alternatingMass_rev_ne {N : ℕ} (hEven : Even N) (i : Fin N) :
    alternatingMass i.rev ≠ alternatingMass i := by
  have hrevNat := rev_val_add i
  rcases hEven with ⟨k, hk⟩
  by_cases hi : i.val % 2 = 0
  · have hri : i.rev.val % 2 ≠ 0 := by omega
    unfold alternatingMass
    rw [if_neg hri, if_pos hi]
    norm_num
  · have hri : i.rev.val % 2 = 0 := by omega
    unfold alternatingMass
    rw [if_pos hri, if_neg hi]
    norm_num

-- Reflect the indices about vertex i, taking the residue in [0, N).
private def reflectIndex {N : ℕ} (i j : Fin N) : Fin N :=
  ⟨((2 * (i.val : ℤ) - (j.val : ℤ)) % (N : ℤ)).toNat, by
    have hi := i.isLt
    have hmod := Int.emod_lt_of_pos (2 * (i.val : ℤ) - (j.val : ℤ))
      (show 0 < (N : ℤ) by omega)
    omega⟩

private theorem reflectIndex_cast {N : ℕ} (i j : Fin N) :
    ((reflectIndex i j).val : ℤ) = (2 * (i.val : ℤ) - (j.val : ℤ)) % (N : ℤ) := by
  have hi := i.isLt
  apply Int.toNat_of_nonneg
  apply Int.emod_nonneg
  omega

private theorem reflectIndex_involutive {N : ℕ} (i : Fin N) :
    Function.Involutive (reflectIndex i) := by
  intro j
  apply Fin.ext
  suffices ht : ((reflectIndex i (reflectIndex i j)).val : ℤ) = (j.val : ℤ) by omega
  rw [reflectIndex_cast, reflectIndex_cast, Int.sub_emod_emod, Int.sub_sub_self]
  exact Int.emod_eq_of_lt (by omega) (by have hj := j.isLt; omega)

private theorem reflectIndex_parity {N : ℕ} (hN : Even N) (i j : Fin N) :
    (reflectIndex i j).val % 2 = j.val % 2 := by
  have hN' : (2 : ℤ) ∣ (N : ℤ) := by
    rcases hN with ⟨k, hk⟩
    exact ⟨(k : ℤ), by omega⟩
  have h := congrArg (· % (2 : ℤ)) (reflectIndex_cast i j)
  rw [Int.emod_emod_of_dvd _ hN'] at h
  omega

private theorem alternatingMass_reflect {N : ℕ} (hEven : Even N) (i j : Fin N) :
    alternatingMass (reflectIndex i j) = alternatingMass j := by
  simp only [alternatingMass, reflectIndex_parity hEven]

private theorem regularAngle_sub {N : ℕ} (i j : Fin N) :
    regularAngle i - regularAngle j = ((i.val : ℝ) - (j.val : ℝ)) *
      (2 * Real.pi / (N : ℝ)) := by
  unfold regularAngle
  ring

private theorem interaction_reflect {N : ℕ} (hN : 0 < (N : ℝ))
    (s : ℝ) (i j : Fin N) :
    interaction s (regularAngle i - regularAngle (reflectIndex i j)) =
      -interaction s (regularAngle i - regularAngle j) := by
  let offset : ℤ := 2 * (i.val : ℤ) - (j.val : ℤ)
  let turns : ℤ := offset / (N : ℤ)
  have hindex : ((reflectIndex i j).val : ℤ) + turns * (N : ℤ) = offset := by
    rw [reflectIndex_cast]
    exact Int.emod_add_ediv_mul offset N
  change ((reflectIndex i j).val : ℤ) + turns * (N : ℤ) =
    2 * (i.val : ℤ) - (j.val : ℤ) at hindex
  have hindexReal := congrArg (fun z : ℤ => (z : ℝ)) hindex
  push_cast at hindexReal
  have hperiod : (N : ℝ) * (2 * Real.pi / (N : ℝ)) = 2 * Real.pi := by
    field_simp [ne_of_gt hN]
  have hshift : regularAngle i - regularAngle (reflectIndex i j) =
      -(regularAngle i - regularAngle j) + (turns : ℝ) * (2 * Real.pi) := by
    rw [regularAngle_sub, regularAngle_sub]
    linear_combination -(2 * Real.pi / (N : ℝ)) * hindexReal + (turns : ℝ) * hperiod
  rw [← interaction_neg, hshift]
  exact (interaction_periodic s).int_mul turns _

private theorem equilibrium {N : ℕ} (hN : 0 < (N : ℝ))
    (hEven : Even N) (s : ℝ) (i : Fin N) :
    (∑ j, (if i = j then 0 else interaction s (regularAngle i - regularAngle j)) *
      alternatingMass j) = 0 := by
  let term (j : Fin N) := interaction s (regularAngle i - regularAngle j) * alternatingMass j
  let e : Fin N ≃ Fin N :=
    { toFun := reflectIndex i
      invFun := reflectIndex i
      left_inv := reflectIndex_involutive i
      right_inv := reflectIndex_involutive i }
  have hpair (j : Fin N) : term (e j) = -term j := by
    change interaction s (regularAngle i - regularAngle (reflectIndex i j)) *
      alternatingMass (reflectIndex i j) = -term j
    rw [interaction_reflect hN, alternatingMass_reflect hEven, neg_mul]
  have hsum : (∑ j, term j) = -(∑ j, term j) := calc
    (∑ j, term j) = ∑ j, term (e j) := (Equiv.sum_comp e term).symm
    _ = ∑ j, -term j := Finset.sum_congr rfl (fun j _ => hpair j)
    _ = -(∑ j, term j) := Finset.sum_neg_distrib term
  -- At j = i the unmasked interaction is also zero.
  calc
    _ = ∑ j, term j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp [term, interaction]
      · simp [hij, term]
    _ = 0 := by linarith only [hsum]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_00163.main := by
  intro N hN hEven s _hs
  have hNnat : 0 < N := by omega
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hNnat
  exact ⟨regularAngle, alternatingMass, regularAngle_strictMono hNreal,
    regularAngle_mem hNreal, regularAngle_rev hEven, alternatingMass_pos,
    ⟨⟨0, hNnat⟩, alternatingMass_rev_ne hEven _⟩, equilibrium hNreal hEven s⟩
