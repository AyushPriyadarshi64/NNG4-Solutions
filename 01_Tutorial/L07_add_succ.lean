namespace MyNat

theorem succ_eq_add_one n : succ n = n + 1 := by
  rw[one_eq_succ_zero]
  rw [add_succ]
  rw [add_zero]
  rfl

end MyNat
