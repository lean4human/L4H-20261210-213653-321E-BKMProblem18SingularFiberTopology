import Target

private noncomputable def bkmUpperHalfToDisk (z0 : ℂ) (hz0 : 0 < z0.im) :
    {w : ℂ // 0 < w.im} ≃ₜ {w : ℂ // ‖w‖ < 1} where
  toFun z := ⟨(z.val - z0) / (z.val - star z0), by
    have hden_im : 0 < (z.val - star z0).im := by
      simp [Complex.sub_im, Complex.star_def, Complex.conj_im]
      linarith [z.property, hz0]
    have hden_ne : z.val - star z0 ≠ 0 := by
      intro h; rw [h] at hden_im; simp at hden_im
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
    have hsq : Complex.normSq (z.val - z0) < Complex.normSq (z.val - star z0) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      nlinarith [z.property, hz0]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    exact hsq⟩
  invFun w := ⟨(z0 - w.val * star z0) / (1 - w.val), by
    have h1w : 1 - w.val ≠ 0 := by
      intro h
      have hw1 : w.val = 1 := sub_eq_zero.mp h |>.symm
      have : ‖w.val‖ = 1 := by rw [hw1, norm_one]
      linarith [w.property]
    have hnsq : Complex.normSq w.val < 1 := by
      rw [← Complex.sq_norm]
      nlinarith [w.property, norm_nonneg w.val]
    have hpos : 0 < Complex.normSq (1 - w.val) := Complex.normSq_pos.mpr h1w
    rw [Complex.div_im]
    have hnum :
        (z0 - w.val * star z0).im * (1 - w.val).re -
        (z0 - w.val * star z0).re * (1 - w.val).im =
        z0.im * (1 - Complex.normSq w.val) := by
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
      ring
    rw [← sub_div, hnum]
    exact div_pos (mul_pos hz0 (by linarith)) hpos⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    have hden_im : 0 < (z.val - star z0).im := by
      simp [Complex.sub_im, Complex.star_def, Complex.conj_im]
      linarith [z.property, hz0]
    have hden_ne : z.val - star z0 ≠ 0 := fun h => by rw [h] at hden_im; simp at hden_im
    have hdiff_ne : z0 - star z0 ≠ 0 := by
      intro h
      have : (z0 - star z0).im = 0 := by rw [h]; simp
      simp [Complex.sub_im, Complex.star_def, Complex.conj_im] at this
      linarith
    have h1 : 1 - (z.val - z0) / (z.val - star z0) = (z0 - star z0) / (z.val - star z0) := by
      field_simp [hden_ne]
      ring
    rw [h1]
    field_simp [hden_ne, hdiff_ne]
    ring
  right_inv w := by
    apply Subtype.ext
    dsimp only
    have h1w : 1 - w.val ≠ 0 := by
      intro h
      have hw1 : w.val = 1 := (sub_eq_zero.mp h).symm
      have : ‖w.val‖ = 1 := by rw [hw1, norm_one]
      linarith [w.property]
    have hdiff_ne : z0 - star z0 ≠ 0 := by
      intro h
      have : (z0 - star z0).im = 0 := by rw [h]; simp
      simp [Complex.sub_im, Complex.star_def, Complex.conj_im] at this
      linarith
    have hden : (z0 - w.val * star z0) / (1 - w.val) - star z0 =
        (z0 - star z0) / (1 - w.val) := by
      field_simp [h1w]
      ring
    rw [hden]
    field_simp [h1w, hdiff_ne]
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.div (continuous_subtype_val.sub continuous_const)
      (continuous_subtype_val.sub continuous_const) ?_
    intro z
    have hden_im : 0 < (z.val - star z0).im := by
      simp [Complex.sub_im, Complex.star_def, Complex.conj_im]
      linarith [z.property, hz0]
    intro h; rw [h] at hden_im; simp at hden_im
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine Continuous.div (continuous_const.sub (continuous_subtype_val.mul continuous_const))
      (continuous_const.sub continuous_subtype_val) ?_
    intro w h
    have hw1 : w.val = 1 := (sub_eq_zero.mp h).symm
    have : ‖w.val‖ = 1 := by rw [hw1, norm_one]
    linarith [w.property]

private noncomputable def bkmDiskToComplex : {w : ℂ // ‖w‖ < 1} ≃ₜ ℂ where
  toFun w := w.val / ((1 - ‖w.val‖ : ℝ) : ℂ)
  invFun u := ⟨u / ((1 + ‖u‖ : ℝ) : ℂ), by
    have hpos : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_one hpos]
    linarith⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    have hpos : 0 < 1 - ‖w.val‖ := by linarith [w.property]
    have hnorm : ‖w.val / ((1 - ‖w.val‖ : ℝ) : ℂ)‖ = ‖w.val‖ / (1 - ‖w.val‖) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hnorm]
    have h1 : 1 + ‖w.val‖ / (1 - ‖w.val‖) = 1 / (1 - ‖w.val‖) := by
      field_simp [hpos.ne']
      ring
    rw [h1]
    have hne : ((1 - ‖w.val‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast at hne ⊢
    field_simp [hne]
  right_inv u := by
    dsimp only
    have hpos : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
    have hnorm : ‖u / ((1 + ‖u‖ : ℝ) : ℂ)‖ = ‖u‖ / (1 + ‖u‖) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hnorm]
    have h1 : 1 - ‖u‖ / (1 + ‖u‖) = 1 / (1 + ‖u‖) := by
      field_simp [hpos.ne']
      ring
    rw [h1]
    have hne : ((1 + ‖u‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast at hne ⊢
    field_simp [hne]
  continuous_toFun := by
    refine Continuous.div continuous_subtype_val
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val.norm)) ?_
    intro w
    exact Complex.ofReal_ne_zero.mpr (by linarith [w.property])
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine Continuous.div continuous_id
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_norm)) ?_
    intro u
    exact Complex.ofReal_ne_zero.mpr (by linarith [norm_nonneg u])

private noncomputable def bkmUpperHalfToComplex (z0 : ℂ) (hz0 : 0 < z0.im) :
    {w : ℂ // 0 < w.im} ≃ₜ ℂ :=
  (bkmUpperHalfToDisk z0 hz0).trans bkmDiskToComplex

private lemma bkmUpperHalfToComplex_zero (z0 : ℂ) (hz0 : 0 < z0.im) :
    bkmUpperHalfToComplex z0 hz0 ⟨z0, hz0⟩ = 0 := by
  simp [bkmUpperHalfToComplex, bkmUpperHalfToDisk, bkmDiskToComplex]

private lemma bkmPoly_dvd_sq {P : Polynomial ℂ} {z : ℂ}
    (h0 : P.eval z = 0) (h1 : P.derivative.eval z = 0) :
    (Polynomial.X - Polynomial.C z) ^ 2 ∣ P := by
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hderiv : P.derivative = R + (Polynomial.X - Polynomial.C z) * R.derivative := by
    rw [hR, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hR0 : R.eval z = 0 := by
    have := h1
    rw [hderiv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
    exact this
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hR0
  refine ⟨S, ?_⟩
  rw [hR, hS, sq]
  ring

private lemma bkmPoly_factor (roots : Fin 5 → ℝ)
    (hprod : (0 : ℝ) < Finset.prod Finset.univ (fun i : Fin 5 => -(roots i)))
    (h0 f0 : ℝ) (z0 : ℂ) (hz0 : 0 < z0.im)
    (hQ0 : (Polynomial.C (h0 : ℂ) * Polynomial.X ^ 2 - Polynomial.C (f0 : ℂ) * Polynomial.X -
      Finset.prod Finset.univ (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))).eval z0 = 0)
    (hQ1 : (Polynomial.derivative (Polynomial.C (h0 : ℂ) * Polynomial.X ^ 2 -
      Polynomial.C (f0 : ℂ) * Polynomial.X -
      Finset.prod Finset.univ (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ)))).eval z0 = 0) :
    ∃ a : ℝ, a < 0 ∧
      ∀ w : ℂ,
        (h0 : ℂ) * w ^ 2 - (f0 : ℂ) * w -
          Finset.prod Finset.univ (fun i : Fin 5 => w - (roots i : ℂ)) =
        -((w - z0) ^ 2 * (w - star z0) ^ 2 * (w - (a : ℂ))) := by
  let QR : Polynomial ℝ :=
    Polynomial.C h0 * Polynomial.X ^ 2 - Polynomial.C f0 * Polynomial.X -
      Finset.prod Finset.univ (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i))
  let QC : Polynomial ℂ :=
    Polynomial.C (h0 : ℂ) * Polynomial.X ^ 2 - Polynomial.C (f0 : ℂ) * Polynomial.X -
      Finset.prod Finset.univ (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))
  have hQC_map : QC = QR.map (algebraMap ℝ ℂ) := by
    simp [QC, QR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_prod, Polynomial.map_C, Polynomial.map_X]
  have hQC_conj_map : QC.map (starRingEnd ℂ) = QC := by
    rw [hQC_map, Polynomial.map_map]
    congr 1
    ext x
    simp
  have hQ0_conj : QC.eval (star z0) = 0 := by
    have h1 : (QC.map (starRingEnd ℂ)).eval (starRingEnd ℂ z0) = starRingEnd ℂ (QC.eval z0) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [hQC_conj_map, hQ0, map_zero] at h1
    simpa [Complex.star_def] using h1
  have hQ1_conj : QC.derivative.eval (star z0) = 0 := by
    have hmap : QC.derivative.map (starRingEnd ℂ) = QC.derivative := by
      rw [← Polynomial.derivative_map, hQC_conj_map]
    have h1 : (QC.derivative.map (starRingEnd ℂ)).eval (starRingEnd ℂ z0) =
        starRingEnd ℂ (QC.derivative.eval z0) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [hmap, hQ1, map_zero] at h1
    simpa [Complex.star_def] using h1
  have hdvd1 : (Polynomial.X - Polynomial.C z0) ^ 2 ∣ QC := bkmPoly_dvd_sq hQ0 hQ1
  have hdvd2 : (Polynomial.X - Polynomial.C (star z0)) ^ 2 ∣ QC := bkmPoly_dvd_sq hQ0_conj hQ1_conj
  have hne_conj : z0 ≠ star z0 := by
    intro h
    have : z0.im = (star z0).im := congrArg Complex.im h
    simp [Complex.star_def, Complex.conj_im] at this
    linarith
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C z0) ^ 2)
      ((Polynomial.X - Polynomial.C (star z0)) ^ 2) := by
    apply IsCoprime.pow
    refine ⟨Polynomial.C ((star z0 - z0)⁻¹), -Polynomial.C ((star z0 - z0)⁻¹), ?_⟩
    have hsub : star z0 - z0 ≠ 0 := sub_ne_zero.mpr hne_conj.symm
    calc Polynomial.C ((star z0 - z0)⁻¹) * (Polynomial.X - Polynomial.C z0) +
          -Polynomial.C ((star z0 - z0)⁻¹) * (Polynomial.X - Polynomial.C (star z0))
        = Polynomial.C ((star z0 - z0)⁻¹) * (Polynomial.C (star z0) - Polynomial.C z0) := by ring
      _ = Polynomial.C ((star z0 - z0)⁻¹ * (star z0 - z0)) := by rw [← map_sub, ← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
  obtain ⟨R, hR⟩ := hcop.mul_dvd hdvd1 hdvd2
  have hP_monic : (Finset.prod Finset.univ
      (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hP_deg : (Finset.prod Finset.univ
      (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))).natDegree = 5 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp [Polynomial.natDegree_X_sub_C]
  have hlin_deg : (Polynomial.C (h0 : ℂ) * Polynomial.X ^ 2 -
      Polynomial.C (f0 : ℂ) * Polynomial.X).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hQC_deg : QC.natDegree = 5 := by
    have hlt : (Polynomial.C (h0 : ℂ) * Polynomial.X ^ 2 -
        Polynomial.C (f0 : ℂ) * Polynomial.X).natDegree <
        (Finset.prod Finset.univ
          (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))).natDegree := by
      omega
    have := Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt
    simpa [QC, hP_deg] using this
  have hQC_lc : QC.leadingCoeff = -1 := by
    rw [Polynomial.leadingCoeff, hQC_deg]
    simp only [QC, Polynomial.coeff_sub]
    have hz1 : (Polynomial.C (h0 : ℂ) * Polynomial.X ^ 2).coeff 5 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp))
    have hz2 : (Polynomial.C (f0 : ℂ) * Polynomial.X).coeff 5 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp))
    have h5 : (Finset.prod Finset.univ
        (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))).coeff 5 = 1 := by
      have hlc : (Finset.prod Finset.univ
          (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))).coeff
          (Finset.prod Finset.univ
            (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))).natDegree = 1 :=
        hP_monic.leadingCoeff
      rwa [hP_deg] at hlc
    rw [hz1, hz2, sub_zero, zero_sub, h5]
  have hD_monic : ((Polynomial.X - Polynomial.C z0) ^ 2 *
      (Polynomial.X - Polynomial.C (star z0)) ^ 2).Monic :=
    ((Polynomial.monic_X_sub_C _).pow 2).mul ((Polynomial.monic_X_sub_C _).pow 2)
  have hD_deg : ((Polynomial.X - Polynomial.C z0) ^ 2 *
      (Polynomial.X - Polynomial.C (star z0)) ^ 2).natDegree = 4 := by
    rw [Polynomial.natDegree_mul (((Polynomial.monic_X_sub_C _).pow 2).ne_zero)
      (((Polynomial.monic_X_sub_C _).pow 2).ne_zero),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hR_ne : R ≠ 0 := by
    intro hR0
    rw [hR0, mul_zero] at hR
    rw [hR, Polynomial.natDegree_zero] at hQC_deg
    omega
  have hR_deg : R.natDegree = 1 := by
    have hmul := Polynomial.natDegree_mul hD_monic.ne_zero hR_ne
    rw [← hR, hQC_deg, hD_deg] at hmul
    omega
  have hR_lc : R.leadingCoeff = -1 := by
    have hlc := congrArg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hD_monic.leadingCoeff, one_mul, hQC_lc] at hlc
    exact hlc.symm
  have hR_eq : R = -(Polynomial.X - Polynomial.C (R.coeff 0)) := by
    have hR1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hR_deg)
    have hc1 : R.coeff 1 = -1 := by
      rw [← hR_deg, ← Polynomial.leadingCoeff, hR_lc]
    rw [hc1, map_neg, map_one, neg_one_mul] at hR1
    conv_lhs => rw [hR1]
    ring
  have hQC0_lhs : QC.eval 0 = -((Finset.prod Finset.univ (fun i : Fin 5 => -(roots i)) : ℝ) : ℂ) := by
    simp [QC, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hQC0_rhs : QC.eval 0 = ((Complex.normSq z0 : ℝ) : ℂ) ^ 2 * R.coeff 0 := by
    conv_lhs => rw [hR, hR_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_neg]
    have hmul : z0 * star z0 = ((Complex.normSq z0 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    calc (0 - z0) ^ 2 * (0 - star z0) ^ 2 * -(0 - R.coeff 0)
        = (z0 * star z0) ^ 2 * R.coeff 0 := by ring
      _ = ((Complex.normSq z0 : ℝ) : ℂ) ^ 2 * R.coeff 0 := by rw [hmul]
  have hnsq_pos : (0 : ℝ) < Complex.normSq z0 := Complex.normSq_pos.mpr (fun h => by
    rw [h] at hz0; simp at hz0)
  let a : ℝ := -(Finset.prod Finset.univ (fun i : Fin 5 => -(roots i))) / (Complex.normSq z0) ^ 2
  have ha_neg : a < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hprod) (pow_pos hnsq_pos 2)
  have ha_eq : R.coeff 0 = (a : ℂ) := by
    have hne : ((Complex.normSq z0 : ℝ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnsq_pos.ne')
    have heq : ((Complex.normSq z0 : ℝ) : ℂ) ^ 2 * R.coeff 0 =
        -((Finset.prod Finset.univ (fun i : Fin 5 => -(roots i)) : ℝ) : ℂ) :=
      hQC0_rhs.symm.trans hQC0_lhs
    have hdiv : R.coeff 0 =
        -((Finset.prod Finset.univ (fun i : Fin 5 => -(roots i)) : ℝ) : ℂ) /
          ((Complex.normSq z0 : ℝ) : ℂ) ^ 2 :=
      eq_div_of_mul_eq hne (by rw [mul_comm]; exact heq)
    rw [hdiv]
    simp [a]
  refine ⟨a, ha_neg, fun w => ?_⟩
  have hev := congrArg (fun p : Polynomial ℂ => p.eval w) hR
  rw [hR_eq, ha_eq] at hev
  simp only [QC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_neg] at hev
  rw [hev]
  ring

private lemma bkm_continuous_pasting {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F1 F2 : Set X} (hF1 : IsClosed F1) (hF2 : IsClosed F2) (huniv : F1 ∪ F2 = Set.univ)
    {f : X → Y} (hf1 : ContinuousOn f F1) (hf2 : ContinuousOn f F2) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have h1 : IsClosed (F1 ∩ f ⁻¹' s) := hf1.preimage_isClosed_of_isClosed hF1 hs
  have h2 : IsClosed (F2 ∩ f ⁻¹' s) := hf2.preimage_isClosed_of_isClosed hF2 hs
  have heq : f ⁻¹' s = (F1 ∩ f ⁻¹' s) ∪ (F2 ∩ f ⁻¹' s) := by
    rw [← Set.union_inter_distrib_right, huniv, Set.univ_inter]
  rw [heq]
  exact h1.union h2

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro roots _h_inj hprod
  dsimp only
  intro value x hx_not_surj
  rcases value with ⟨h0, f0⟩
  rcases x with ⟨⟨z0, μ0⟩, ⟨hz0, hmom0⟩⟩
  let P : Polynomial ℂ :=
    Finset.prod Finset.univ (fun i : Fin 5 => Polynomial.X - Polynomial.C (roots i : ℂ))
  let S : ℂ × ℂ → ℂ := fun p => p.2 ^ 2 / 2 + P.eval p.1 / p.1
  let momentum : ℂ × ℂ → ℝ × ℝ := fun phase =>
    let eigenvalue := phase.1
    let numerator : ℂ := Finset.prod Finset.univ (fun i : Fin 5 => eigenvalue - (roots i : ℂ))
    let separationValue := phase.2 ^ 2 / 2 + numerator / eigenvalue
    let h := separationValue.im / eigenvalue.im
    (h, eigenvalue.re * h - separationValue.re)
  have hS_eq : ∀ p : ℂ × ℂ,
      p.2 ^ 2 / 2 + (Finset.prod Finset.univ (fun i : Fin 5 => p.1 - (roots i : ℂ))) / p.1 = S p := by
    intro p; simp [S, P, Polynomial.eval_prod]
  have hmom_rel : ∀ p : ℂ × ℂ, 0 < p.1.im →
      S p = ((momentum p).1 : ℂ) * p.1 - ((momentum p).2 : ℂ) := by
    intro p hp
    apply Complex.ext
    · simp only [momentum, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hS_eq]
      ring
    · simp only [momentum, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sub_zero, hS_eq]
      exact (div_mul_cancel₀ (S p).im hp.ne').symm
  have hmom_iff : ∀ p : ℂ × ℂ, 0 < p.1.im →
      (momentum p = (h0, f0) ↔ S p = (h0 : ℂ) * p.1 - (f0 : ℂ)) := by
    intro p hp
    constructor
    · intro hm
      have := hmom_rel p hp
      rw [hm] at this
      exact this
    · intro hS
      have h1 : (S p).im / p.1.im = h0 := by
        rw [hS]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, sub_zero]
        exact mul_div_cancel_right₀ h0 hp.ne'
      have h2 : p.1.re * h0 - (S p).re = f0 := by
        rw [hS]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        ring
      ext
      · simpa [momentum, hS_eq] using h1
      · simpa [momentum, hS_eq, h1] using h2
  have hz0_ne : z0 ≠ 0 := fun h => by rw [h] at hz0; simp at hz0
  -- Step 1: Differentiability and critical point equations μ0 = 0, Q(z0) = 0, Q'(z0) = 0
  let Φ : ℂ × ℂ → ℂ := fun p => S p - ((h0 : ℂ) * p.1 - (f0 : ℂ))
  have hP_deriv : HasDerivAt (fun z : ℂ => P.eval z) (P.derivative.eval z0) z0 :=
    P.hasDerivAt z0
  have hdiv_deriv : HasDerivAt (fun z : ℂ => P.eval z / z)
      ((P.derivative.eval z0 * z0 - P.eval z0) / z0 ^ 2) z0 := by
    have h := hP_deriv.fun_div (hasDerivAt_id' z0) hz0_ne
    simpa only [mul_one] using h
  have h1_deriv : HasDerivAt (fun z : ℂ => P.eval z / z - ((h0 : ℂ) * z - (f0 : ℂ)))
      ((P.derivative.eval z0 * z0 - P.eval z0) / z0 ^ 2 - (h0 : ℂ)) z0 := by
    have hlin : HasDerivAt (fun z : ℂ => (h0 : ℂ) * z - (f0 : ℂ)) (h0 : ℂ) z0 := by
      simpa using ((hasDerivAt_id z0).const_mul (h0 : ℂ)).sub_const (f0 : ℂ)
    exact hdiv_deriv.sub hlin
  have h2_deriv : HasDerivAt (fun w : ℂ => w ^ 2 / 2) μ0 μ0 := by
    have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * μ0) μ0 := by
      simpa using (hasDerivAt_pow 2 μ0)
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using hsq.div_const 2
  let c0 : ℂ := (P.derivative.eval z0 * z0 - P.eval z0) / z0 ^ 2 - (h0 : ℂ)
  let DΦ : ℂ × ℂ →L[ℝ] ℂ :=
    ((c0 • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    ((μ0 • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hΦ_fderiv : HasFDerivAt Φ DΦ (z0, μ0) := by
    have hpart1 : HasFDerivAt (fun p : ℂ × ℂ => P.eval p.1 / p.1 - ((h0 : ℂ) * p.1 - (f0 : ℂ)))
        (((c0 • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z0, μ0) := by
      have hf := (h1_deriv.hasFDerivAt.restrictScalars ℝ).comp (z0, μ0)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ))
      refine hf.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp [c0, mul_comm]
    have hpart2 : HasFDerivAt (fun p : ℂ × ℂ => p.2 ^ 2 / 2)
        (((μ0 • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
          (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z0, μ0) := by
      have hf := (h2_deriv.hasFDerivAt.restrictScalars ℝ).comp (z0, μ0)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ))
      refine hf.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp [mul_comm]
    have hadd := hpart2.add hpart1
    have hfeq : (fun p : ℂ × ℂ => p.2 ^ 2 / 2) +
        (fun p : ℂ × ℂ => P.eval p.1 / p.1 - ((h0 : ℂ) * p.1 - (f0 : ℂ))) = Φ := by
      ext p; dsimp [Φ, S]; ring
    rw [hfeq] at hadd
    refine hadd.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [DΦ, add_comm]
  have hS_diff : DifferentiableAt ℝ S (z0, μ0) := by
    have hlin : DifferentiableAt ℝ (fun p : ℂ × ℂ => (h0 : ℂ) * p.1 - (f0 : ℂ)) (z0, μ0) :=
      ((differentiableAt_const (h0 : ℂ)).mul differentiableAt_fst).sub (differentiableAt_const _)
    have h := hΦ_fderiv.differentiableAt.add hlin
    have heq : Φ + (fun p : ℂ × ℂ => (h0 : ℂ) * p.1 - (f0 : ℂ)) = S := by
      ext p; dsimp [Φ]; ring
    rwa [heq] at h
  have hmom_diff : DifferentiableAt ℝ momentum (z0, μ0) := by
    have hSim : DifferentiableAt ℝ (fun p : ℂ × ℂ => (S p).im) (z0, μ0) :=
      Complex.imCLM.differentiableAt.comp (z0, μ0) hS_diff
    have hSre : DifferentiableAt ℝ (fun p : ℂ × ℂ => (S p).re) (z0, μ0) :=
      Complex.reCLM.differentiableAt.comp (z0, μ0) hS_diff
    have hpim : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.1.im) (z0, μ0) :=
      Complex.imCLM.differentiableAt.comp (z0, μ0) differentiableAt_fst
    have hpre : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.1.re) (z0, μ0) :=
      Complex.reCLM.differentiableAt.comp (z0, μ0) differentiableAt_fst
    have hinv : DifferentiableAt ℝ (fun p : ℂ × ℂ => (p.1.im)⁻¹) (z0, μ0) :=
      (differentiableAt_inv hz0.ne').comp (z0, μ0) hpim
    have him : DifferentiableAt ℝ (fun p : ℂ × ℂ => (S p).im / p.1.im) (z0, μ0) := by
      have h := hSim.mul hinv
      have heq : (fun p : ℂ × ℂ => (S p).im) * (fun p : ℂ × ℂ => (p.1.im)⁻¹) =
          fun p : ℂ × ℂ => (S p).im / p.1.im := by
        ext p; exact (div_eq_mul_inv _ _).symm
      rwa [heq] at h
    have hre : DifferentiableAt ℝ (fun p : ℂ × ℂ =>
        p.1.re * ((S p).im / p.1.im) - (S p).re) (z0, μ0) :=
      (hpre.mul him).sub hSre
    have hpair := him.prodMk hre
    convert hpair using 1
    ext p <;> simp [momentum, hS_eq]
  -- Relate fderiv of Φ to L ∘ fderiv of momentum
  let L0 : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) z0) -
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hΦ_eq_L : ∀ᶠ p in nhds (z0, μ0),
      Φ p = (((momentum p).1 - h0 : ℝ) : ℂ) * p.1 - (((momentum p).2 - f0 : ℝ) : ℂ) := by
    have hopen : IsOpen {p : ℂ × ℂ | 0 < p.1.im} :=
      isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
    filter_upwards [hopen.mem_nhds hz0] with p hp
    simp only [Φ, hmom_rel p hp]
    push_cast
    ring
  have hΦ_fderiv2 : HasFDerivAt Φ (L0.comp (fderiv ℝ momentum (z0, μ0))) (z0, μ0) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => ((momentum p).1 - h0 : ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ momentum (z0, μ0))) (z0, μ0) := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) ).comp
        (z0, μ0) hmom_diff.hasFDerivAt
      exact this.sub_const h0
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => ((momentum p).2 - f0 : ℝ))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ momentum (z0, μ0))) (z0, μ0) := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) ).comp
        (z0, μ0) hmom_diff.hasFDerivAt
      exact this.sub_const f0
    have h1c : HasFDerivAt (fun p : ℂ × ℂ => (((momentum p).1 - h0 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (fderiv ℝ momentum (z0, μ0)))) (z0, μ0) :=
      Complex.ofRealCLM.hasFDerivAt.comp (z0, μ0) h1
    have h2c : HasFDerivAt (fun p : ℂ × ℂ => (((momentum p).2 - f0 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (fderiv ℝ momentum (z0, μ0)))) (z0, μ0) :=
      Complex.ofRealCLM.hasFDerivAt.comp (z0, μ0) h2
    have hmul := h1c.mul (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) )
    have hsub := hmul.sub h2c
    have hval1 : ((momentum (z0, μ0)).1 - h0 : ℝ) = 0 := by
      have : momentum (z0, μ0) = (h0, f0) := hmom0
      rw [this]; simp
    refine (hsub.congr_of_eventuallyEq hΦ_eq_L).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [L0, hval1, Complex.real_smul, mul_comm]
  have hDΦ_eq : DΦ = L0.comp (fderiv ℝ momentum (z0, μ0)) :=
    hΦ_fderiv.unique hΦ_fderiv2
  have hL0_bij : Function.Bijective L0 := by
    constructor
    · intro ⟨u1, v1⟩ ⟨u2, v2⟩ heq
      have h1 : (u1 : ℂ) * z0 - (v1 : ℂ) = (u2 : ℂ) * z0 - (v2 : ℂ) := by
        simpa [L0, Complex.real_smul] using heq
      have him := congrArg Complex.im h1
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sub_zero] at him
      have hu : u1 = u2 := mul_right_cancel₀ hz0.ne' him
      subst hu
      have hre := congrArg Complex.re h1
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      have hv : v1 = v2 := by linarith
      exact Prod.ext rfl hv
    · intro z
      refine ⟨(z.im / z0.im, z0.re * (z.im / z0.im) - z.re), ?_⟩
      apply Complex.ext
      · simp [L0, Complex.real_smul]; ring
      · simp [L0, Complex.real_smul, div_mul_cancel₀ _ hz0.ne']
  have hDΦ_not_surj : ¬ Function.Surjective DΦ := by
    intro hsurj
    apply hx_not_surj
    intro y
    obtain ⟨v, hv⟩ := hsurj (L0 y)
    rw [hDΦ_eq, ContinuousLinearMap.comp_apply] at hv
    exact ⟨v, hL0_bij.1 hv⟩
  have hμ0 : μ0 = 0 := by
    by_contra hne
    apply hDΦ_not_surj
    intro z
    refine ⟨(0, z / μ0), ?_⟩
    simp [DΦ, mul_div_cancel₀ z hne]
  have hc0 : c0 = 0 := by
    by_contra hne
    apply hDΦ_not_surj
    intro z
    refine ⟨(z / c0, 0), ?_⟩
    simp [DΦ, mul_div_cancel₀ z hne]
  -- Deduce Q(z0) = 0 and Q'(z0) = 0
  let QC : Polynomial ℂ :=
    Polynomial.C (h0 : ℂ) * Polynomial.X ^ 2 - Polynomial.C (f0 : ℂ) * Polynomial.X - P
  have hS0 : S (z0, μ0) = (h0 : ℂ) * z0 - (f0 : ℂ) := (hmom_iff (z0, μ0) hz0).mp hmom0
  have hQ0 : QC.eval z0 = 0 := by
    simp only [S, hμ0, zero_pow (two_ne_zero), zero_div, zero_add] at hS0
    have hP0 : P.eval z0 = ((h0 : ℂ) * z0 - (f0 : ℂ)) * z0 :=
      (div_eq_iff hz0_ne).mp hS0
    simp only [QC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hP0]
    ring
  have hQ1 : QC.derivative.eval z0 = 0 := by
    have hP0 : P.eval z0 = (h0 : ℂ) * z0 ^ 2 - (f0 : ℂ) * z0 := by
      simp only [QC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at hQ0
      linear_combination -hQ0
    have hderiv_eq : QC.derivative.eval z0 = 2 * (h0 : ℂ) * z0 - (f0 : ℂ) - P.derivative.eval z0 := by
      simp only [QC, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_pow, Polynomial.derivative_X, zero_mul, zero_add, mul_one]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      ring
    have hc0' : P.derivative.eval z0 * z0 - P.eval z0 = (h0 : ℂ) * z0 ^ 2 := by
      have : (P.derivative.eval z0 * z0 - P.eval z0) / z0 ^ 2 = (h0 : ℂ) := sub_eq_zero.mp hc0
      exact (div_eq_iff (pow_ne_zero 2 hz0_ne)).mp this
    have hP1 : P.derivative.eval z0 * z0 = (2 * (h0 : ℂ) * z0 - (f0 : ℂ)) * z0 := by
      linear_combination hc0' + hP0
    have hP1' : P.derivative.eval z0 = 2 * (h0 : ℂ) * z0 - (f0 : ℂ) :=
      mul_right_cancel₀ hz0_ne hP1
    rw [hderiv_eq, hP1', sub_self]
  -- Step 2: Factor Q(w) = -((w - z0)^2 * (w - star z0)^2 * (w - a)) with a < 0
  obtain ⟨a, ha_neg, hfactor⟩ := bkmPoly_factor roots hprod h0 f0 z0 hz0 hQ0 hQ1
  -- Step 3: Define continuous nonzero g on the upper half-plane
  let g : {w : ℂ // 0 < w.im} → ℂ := fun w =>
    (w.val - star z0) * Complex.exp (Complex.log (-2 * (w.val - (a : ℂ)) / w.val) / 2)
  have hslit : ∀ w : {w : ℂ // 0 < w.im}, -2 * (w.val - (a : ℂ)) / w.val ∈ Complex.slitPlane := by
    intro w
    apply Or.inr
    have hw_ne : w.val ≠ 0 := fun h => by have := w.property; rw [h] at this; exact lt_irrefl 0 this
    have hpos : 0 < Complex.normSq w.val := Complex.normSq_pos.mpr hw_ne
    have him : (-2 * (w.val - (a : ℂ)) / w.val).im = -2 * a * w.val.im / Complex.normSq w.val := by
      rw [Complex.div_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]
    exact (div_pos (mul_pos (by linarith) w.property) hpos).ne'
  have hg_cont : Continuous g := by
    refine (continuous_subtype_val.sub continuous_const).mul ?_
    refine Complex.continuous_exp.comp ?_
    refine Continuous.div_const ?_ 2
    have hinner : Continuous (fun w : {w : ℂ // 0 < w.im} =>
        -2 * (w.val - (a : ℂ)) / w.val) :=
      (continuous_const.mul (continuous_subtype_val.sub continuous_const)).div
        continuous_subtype_val (fun w h => by have := w.property; rw [h] at this; exact lt_irrefl 0 this)
    rw [continuous_iff_continuousAt]
    intro w
    exact ContinuousAt.comp
      (g := Complex.log)
      (f := fun w : {w : ℂ // 0 < w.im} => -2 * (w.val - (a : ℂ)) / w.val)
      (Complex.hasDerivAt_log (hslit w)).continuousAt
      hinner.continuousAt
  have hg_ne : ∀ w : {w : ℂ // 0 < w.im}, g w ≠ 0 := by
    intro w
    apply mul_ne_zero
    · intro h
      have him : (w.val - star z0).im = 0 := by rw [h]; simp
      simp [Complex.sub_im, Complex.star_def, Complex.conj_im] at him
      linarith [w.property, hz0]
    · exact Complex.exp_ne_zero _
  have hg_sq : ∀ w : {w : ℂ // 0 < w.im},
      ((w.val - z0) * g w) ^ 2 =
        2 * ((h0 : ℂ) * w.val - (f0 : ℂ) - P.eval w.val / w.val) := by
    intro w
    have hw_ne : w.val ≠ 0 := fun h => by have := w.property; rw [h] at this; exact lt_irrefl 0 this
    have harg_ne : -2 * (w.val - (a : ℂ)) / w.val ≠ 0 :=
      Complex.slitPlane_ne_zero (hslit w)
    have hexp : Complex.exp (Complex.log (-2 * (w.val - (a : ℂ)) / w.val) / 2) ^ 2 =
        -2 * (w.val - (a : ℂ)) / w.val := by
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log harg_ne]
    calc ((w.val - z0) * g w) ^ 2
        = (w.val - z0) ^ 2 * (w.val - star z0) ^ 2 *
            Complex.exp (Complex.log (-2 * (w.val - (a : ℂ)) / w.val) / 2) ^ 2 := by
          simp only [g]; ring
      _ = (w.val - z0) ^ 2 * (w.val - star z0) ^ 2 * (-2 * (w.val - (a : ℂ)) / w.val) := by
          rw [hexp]
      _ = 2 * (-((w.val - z0) ^ 2 * (w.val - star z0) ^ 2 * (w.val - (a : ℂ)))) / w.val := by
          ring
      _ = 2 * ((h0 : ℂ) * w.val ^ 2 - (f0 : ℂ) * w.val - P.eval w.val) / w.val := by
          have hf := hfactor w.val
          simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          rw [← hf]
      _ = 2 * ((h0 : ℂ) * w.val - (f0 : ℂ) - P.eval w.val / w.val) := by
          field_simp [hw_ne]
  -- Step 4: Characterize the fiber via the two branches μ = ± (w - z0) * g(w)
  let fiber := {phase : ℂ × ℂ // 0 < phase.1.im ∧ momentum phase = (h0, f0)}
  have hfiber_iff : ∀ p : ℂ × ℂ, (hp : 0 < p.1.im) →
      (momentum p = (h0, f0) ↔
        p.2 = (p.1 - z0) * g ⟨p.1, hp⟩ ∨ p.2 = -((p.1 - z0) * g ⟨p.1, hp⟩)) := by
    intro p hp
    rw [hmom_iff p hp]
    have hsq : p.2 ^ 2 = ((p.1 - z0) * g ⟨p.1, hp⟩) ^ 2 ↔
        S p = (h0 : ℂ) * p.1 - (f0 : ℂ) := by
      rw [hg_sq ⟨p.1, hp⟩]
      constructor
      · intro h
        simp only [S]
        linear_combination h / 2
      · intro h
        simp only [S] at h
        linear_combination 2 * h
    rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]
  -- Step 5: Build the explicit Homeomorph fiber ≃ₜ {point : ℂ × ℂ // point.1 = 0 ∨ point.2 = 0}
  let φ : {w : ℂ // 0 < w.im} ≃ₜ ℂ := bkmUpperHalfToComplex z0 hz0
  have hφ0 : φ ⟨z0, hz0⟩ = 0 := bkmUpperHalfToComplex_zero z0 hz0
  let Target := {point : ℂ × ℂ // point.1 = 0 ∨ point.2 = 0}
  let toFun : fiber → Target := fun y =>
    let w : {w : ℂ // 0 < w.im} := ⟨y.val.1, y.property.1⟩
    if y.val.2 = (w.val - z0) * g w then
      ⟨(φ w, 0), Or.inr rfl⟩
    else
      ⟨(0, φ w), Or.inl rfl⟩
  let invFun : Target → fiber := fun q =>
    if q.val.2 = 0 then
      let w := φ.symm q.val.1
      ⟨(w.val, (w.val - z0) * g w), ⟨w.property, (hfiber_iff _ w.property).mpr (Or.inl rfl)⟩⟩
    else
      let w := φ.symm q.val.2
      ⟨(w.val, -((w.val - z0) * g w)), ⟨w.property, (hfiber_iff _ w.property).mpr (Or.inr rfl)⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro y
    apply Subtype.ext
    dsimp only [toFun, invFun]
    by_cases h1 : y.val.2 = (y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩
    · simp only [h1, ↓reduceIte, φ.symm_apply_apply]
      exact Prod.ext rfl h1.symm
    · simp only [h1, ↓reduceIte]
      by_cases h2 : φ ⟨y.val.1, y.property.1⟩ = 0
      · have hweq : (⟨y.val.1, y.property.1⟩ : {w : ℂ // 0 < w.im}) = ⟨z0, hz0⟩ :=
          φ.injective (h2.trans hφ0.symm)
        have hy1 : y.val.1 = z0 := congrArg Subtype.val hweq
        have hbr := (hfiber_iff y.val y.property.1).mp y.property.2
        have hy2 : y.val.2 = 0 := by
          rcases hbr with hbr | hbr <;> simp [hy1] at hbr <;> exact hbr
        exfalso
        apply h1
        simp [hy1, hy2]
      · simp only [h2, ↓reduceIte, φ.symm_apply_apply]
        have hbr := (hfiber_iff y.val y.property.1).mp y.property.2
        have hneg : y.val.2 = -((y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩) := hbr.resolve_left h1
        exact Prod.ext rfl hneg.symm
  have hright : Function.RightInverse invFun toFun := by
    intro q
    apply Subtype.ext
    dsimp only [toFun, invFun]
    by_cases hq2 : q.val.2 = 0
    · simp only [hq2, ↓reduceIte, φ.apply_symm_apply]
      exact Prod.ext rfl hq2.symm
    · have hq1 : q.val.1 = 0 := q.property.resolve_right hq2
      simp only [hq2, ↓reduceIte]
      have hne0 : (φ.symm q.val.2).val ≠ z0 := by
        intro heq
        have hsub : φ.symm q.val.2 = ⟨z0, hz0⟩ := Subtype.ext heq
        have : q.val.2 = 0 := by
          calc q.val.2 = φ (φ.symm q.val.2) := (φ.apply_symm_apply _).symm
            _ = φ ⟨z0, hz0⟩ := by rw [hsub]
            _ = 0 := hφ0
        exact hq2 this
      have hprod_ne : ((φ.symm q.val.2).val - z0) * g (φ.symm q.val.2) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hne0) (hg_ne _)
      have hnot : -(((φ.symm q.val.2).val - z0) * g (φ.symm q.val.2)) ≠
          ((φ.symm q.val.2).val - z0) * g (φ.symm q.val.2) := by
        intro heq
        apply hprod_ne
        have : (2 : ℂ) * (((φ.symm q.val.2).val - z0) * g (φ.symm q.val.2)) = 0 := by
          linear_combination -heq
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      simp only [hnot, ↓reduceIte, φ.apply_symm_apply]
      exact Prod.ext hq1.symm rfl
  have hcont_to : Continuous toFun := by
    let F1 : Set fiber := {y | y.val.2 = (y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩}
    let F2 : Set fiber := {y | y.val.2 = -((y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩)}
    have hproj : Continuous (fun y : fiber => (⟨y.val.1, y.property.1⟩ : {w : ℂ // 0 < w.im})) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hbr_cont : Continuous (fun y : fiber =>
        (y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩) :=
      ((continuous_fst.comp continuous_subtype_val).sub continuous_const).mul
        (hg_cont.comp hproj)
    have hF1 : IsClosed F1 :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) hbr_cont
    have hF2 : IsClosed F2 :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) hbr_cont.neg
    have huniv : F1 ∪ F2 = Set.univ := by
      ext y; simp only [Set.mem_union, Set.mem_univ, iff_true, F1, F2, Set.mem_ofPred_eq]
      exact (hfiber_iff y.val y.property.1).mp y.property.2
    refine bkm_continuous_pasting hF1 hF2 huniv ?_ ?_
    · have hf1 : Continuous (fun y : fiber =>
          (⟨(φ ⟨y.val.1, y.property.1⟩, 0), Or.inr rfl⟩ : Target)) :=
        ((φ.continuous.comp hproj).prodMk continuous_const).subtype_mk _
      refine hf1.continuousOn.congr fun y hy => ?_
      have hy' : y.val.2 = (y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩ := hy
      simp [toFun, hy']
    · have hf2 : Continuous (fun y : fiber =>
          (⟨(0, φ ⟨y.val.1, y.property.1⟩), Or.inl rfl⟩ : Target)) :=
        (continuous_const.prodMk (φ.continuous.comp hproj)).subtype_mk _
      refine hf2.continuousOn.congr fun y hy => ?_
      dsimp only [toFun]
      split_ifs with h1
      · apply Subtype.ext
        have hzero : (y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩ = 0 := by
          have hy' : y.val.2 = -((y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩) := hy
          have : (2 : ℂ) * ((y.val.1 - z0) * g ⟨y.val.1, y.property.1⟩) = 0 := by
            linear_combination h1.symm + hy'
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        have hy1 : y.val.1 = z0 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (hg_ne _))
        have hsub : (⟨y.val.1, y.property.1⟩ : {w : ℂ // 0 < w.im}) = ⟨z0, hz0⟩ := Subtype.ext hy1
        rw [hsub, hφ0]
      · rfl
  have hcont_inv : Continuous invFun := by
    let G1 : Set Target := {q | q.val.2 = 0}
    let G2 : Set Target := {q | q.val.1 = 0}
    have hG1 : IsClosed G1 :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have hG2 : IsClosed G2 :=
      isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    have huniv : G1 ∪ G2 = Set.univ := by
      ext q; simp only [Set.mem_union, Set.mem_univ, iff_true, G1, G2, Set.mem_ofPred_eq]
      exact q.property.symm
    refine bkm_continuous_pasting hG1 hG2 huniv ?_ ?_
    · have hg1 : Continuous (fun q : Target =>
          (⟨((φ.symm q.val.1).val, ((φ.symm q.val.1).val - z0) * g (φ.symm q.val.1)),
            ⟨(φ.symm q.val.1).property,
              (hfiber_iff _ (φ.symm q.val.1).property).mpr (Or.inl rfl)⟩⟩ : fiber)) := by
        have hφ1 : Continuous (fun q : Target => φ.symm q.val.1) :=
          φ.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
        refine Continuous.subtype_mk ?_ _
        refine (continuous_subtype_val.comp hφ1).prodMk ?_
        exact ((continuous_subtype_val.comp hφ1).sub continuous_const).mul (hg_cont.comp hφ1)
      refine hg1.continuousOn.congr fun q hq => ?_
      have hq' : q.val.2 = 0 := hq
      simp [invFun, hq']
    · have hg2 : Continuous (fun q : Target =>
          (⟨((φ.symm q.val.2).val, -(((φ.symm q.val.2).val - z0) * g (φ.symm q.val.2))),
            ⟨(φ.symm q.val.2).property,
              (hfiber_iff _ (φ.symm q.val.2).property).mpr (Or.inr rfl)⟩⟩ : fiber)) := by
        have hφ2 : Continuous (fun q : Target => φ.symm q.val.2) :=
          φ.symm.continuous.comp (continuous_snd.comp continuous_subtype_val)
        refine Continuous.subtype_mk ?_ _
        refine (continuous_subtype_val.comp hφ2).prodMk ?_
        exact (((continuous_subtype_val.comp hφ2).sub continuous_const).mul
          (hg_cont.comp hφ2)).neg
      refine hg2.continuousOn.congr fun q hq => ?_
      dsimp only [invFun]
      split_ifs with hq2
      · apply Subtype.ext
        have hq1 : q.val.1 = 0 := hq
        have hsym0 : φ.symm 0 = ⟨z0, hz0⟩ := by
          rw [← hφ0, φ.symm_apply_apply]
        simp [hq1, hq2, hsym0]
      · rfl
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv
  }, ?_⟩
  simp [toFun, hμ0, hφ0]
