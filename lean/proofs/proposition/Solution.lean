-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Analytic.MeijerZeroCount.Result

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  let scales : Fin 2 → ℝ := fun _ => 1
  let a : Fin 2 → ℝ := ![((2 : ℕ) : ℝ) + 1, ((2 : ℕ) : ℝ) + 1]
  let b : Fin 2 → ℝ := ![1, ((2 * 2 + 2 : ℕ) : ℝ) + 1]
  have hscale : ∀ i, 0 < scales i := by
    intro i
    norm_num [scales]
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    fin_cases i <;> norm_num [a]
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    fin_cases i <;> norm_num [b]
  have hμ : 1 < FoxHZeroCount.excess a b := by
    norm_num [FoxHZeroCount.excess, Fin.sum_univ_two, a, b]
  have hρ : FoxHZeroCount.radius scales scales = 1 := by
    simp [FoxHZeroCount.radius, scales]
  have hkernel : FoxHZeroCount.gammaQuot scales scales a b =
      D5.S3.Analytic.MeijerZeroCount.Defs.gammaQuot a b := by
    funext s
    simp [FoxHZeroCount.gammaQuot, D5.S3.Analytic.MeijerZeroCount.Defs.gammaQuot,
      scales, add_comm]
  have hzerosH :
      {x : ℝ | x ∈ Set.Ioo 0 (FoxHZeroCount.radius scales scales) ∧
        FoxHZeroCount.foxH scales scales a b x = 0} =
      {x : ℝ | x ∈ Set.Ioo 0 1 ∧ D5.S3.Analytic.MeijerZeroCount.Defs.meijerG a b x = 0} := by
    simp only [hρ, FoxHZeroCount.foxH, if_pos hμ, hkernel,
      D5.S3.Analytic.MeijerZeroCount.Defs.meijerG]
  have hzerosQ :
      {t : ℝ | t ∈ Set.Ioo 0 1 ∧ FoxHZeroCount.control scales scales a b t = 0} =
      {t : ℝ | t ∈ Set.Ioo 0 1 ∧ D5.S3.Analytic.MeijerZeroCount.Defs.control a b t = 0} := by
    ext t
    apply and_congr_right
    intro ht
    have hcontrol : FoxHZeroCount.control scales scales a b t =
        D5.S3.Analytic.MeijerZeroCount.Defs.control a b t / (1 - t) := by
      simp only [FoxHZeroCount.control, D5.S3.Analytic.MeijerZeroCount.Defs.control, scales,
        div_one, Real.rpow_one, Fin.sum_univ_two, div_eq_mul_inv]
      ring
    rw [hcontrol, div_eq_iff (sub_ne_zero.mpr (ne_of_gt ht.2)), zero_mul]
  have hcount := h 2 2 scales scales a b (by decide) (by decide) hscale hscale ha hb
    (le_of_lt (lt_trans zero_lt_one hμ)) (le_of_eq hρ) rfl
  have hz := D5.S3.Analytic.MeijerZeroCount.Result.family 2 2 1
    (by decide) (by decide) (by norm_num)
  change
    {x : ℝ | x ∈ Set.Ioo 0 1 ∧
      D5.S3.Analytic.MeijerZeroCount.Defs.meijerG a b x = 0}.encard = ((2 : ℕ) : ENat) ∧
    {t : ℝ | t ∈ Set.Ioo 0 1 ∧
      D5.S3.Analytic.MeijerZeroCount.Defs.control a b t = 0}.encard = 1 at hz
  rw [hzerosH, hzerosQ, hz.1, hz.2] at hcount
  norm_num at hcount
