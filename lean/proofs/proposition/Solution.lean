import Target
import E117

open E117

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  specialize h 2 (by decide) 2
  have hmem : ∀ t, symp (Complex.I • word (fun q => if q.val = 0 then 2 else 0)) (actual t) := by
    rw [jEq, actual_eq]
    exact circSymp skewA skewB skewC skewD
  have hr : MeasureTheory.volume
      {y : Angles | Module.finrank ℝ (LinearMap.range (fderiv ℝ
        (fun t => entries (actual t)) y).toLinearMap) ≠ 10} = 0 := by
    rw [actual_eq]
    exact fullRank
  have hv : symp (Complex.I • word (fun q => if q.val = 0 then 2 else 0)) V := by
    rw [jEq]; exact Vsymp
  have he : ∃ x : Angles, actual x = V := h C axes wires blocks hmem hr V hv
  rw [actual_eq] at he
  obtain ⟨x, hx⟩ := he
  exact missedV x hx
