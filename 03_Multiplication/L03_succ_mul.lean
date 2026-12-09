namespace MyNat

theorem succ_mul (a b : ℕ) : succ a * b = a * b + b := by
  induction b with d hd
  rw[mul_zero,mul_zero,add_zero]
  rfl
  rw[mul_succ]
  rw[hd]
  rw[mul_succ]
  rw[add_succ,add_succ]
  rw[add_assoc,add_assoc]
  nth_rewrite 2 [add_comm]
  rfl

end MyNat
