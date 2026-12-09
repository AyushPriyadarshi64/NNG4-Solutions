namespace MyNat

theorem mul_assoc (a b c : ℕ) : (a * b) * c = a * (b * c) := by
  induction c with d hd
  nth_rewrite 1 [mul_zero]
  nth_rewrite 1 [mul_zero]
  nth_rewrite 1 [mul_zero]
  rfl
  rw[mul_succ,mul_succ]
  rw[mul_add]
  rw[hd]
  rfl

end MyNat
