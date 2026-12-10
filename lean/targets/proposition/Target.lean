import Mathlib

def wishpool_target_prop : Prop := (
  ∀ roots : Fin 5 → ℝ,
    Function.Injective roots →
    (0 : ℝ) < Finset.prod Finset.univ (fun i : Fin 5 => -(roots i)) →
    let momentum : ℂ × ℂ → ℝ × ℝ := fun phase =>
      let eigenvalue := phase.1
      let numerator : ℂ :=
        Finset.prod Finset.univ (fun i : Fin 5 => eigenvalue - (roots i : ℂ))
      let separationValue := phase.2 ^ 2 / 2 + numerator / eigenvalue
      let h := separationValue.im / eigenvalue.im
      (h, eigenvalue.re * h - separationValue.re)
    ∀ value : ℝ × ℝ,
      let fiber := {phase : ℂ × ℂ // 0 < phase.1.im ∧ momentum phase = value}
      ∀ x : fiber,
        (¬ Function.Surjective (fderiv ℝ momentum x.val)) →
        ∃ equivalence : Homeomorph fiber
          {point : ℂ × ℂ // point.1 = 0 ∨ point.2 = 0},
          (equivalence x).val = (0, 0)
)
