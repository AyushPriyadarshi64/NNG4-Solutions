namespace MyNat

theorem mul_pow (a b n : ℕ) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with d hd
  repeat rw[pow_zero]
  rw[mul_one]
  rfl
  rw[pow_succ,pow_succ,pow_succ]
  rw[hd]
  rw[mul_assoc,mul_assoc,←mul_assoc (b^d),mul_comm (b^d),mul_assoc a]
  rfl

end MyNat
