namespace MyNat

example : (2 : ℕ) + 2 = 4 := by
  nth_rewrite 2 [two_eq_succ_one]
  rw[add_succ]
  rw[four_eq_succ_three]
  rw[one_eq_succ_zero]
  rw[add_succ]
  rw[add_zero]
  rw[three_eq_succ_two]
  rfl

end MyNat
