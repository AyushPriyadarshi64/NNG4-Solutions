namespace MyNat

theorem add_sq (a b : ℕ) : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by
  repeat rw[pow_two]
  rw[mul_add]
  repeat rw[add_mul]
  rw[mul_comm b a]
  rw[add_assoc (a*a)]
  rw[←add_assoc (a*b)]
  rw[←two_mul]
  rw[add_comm (2 * (a * b)) (b*b)]
  rw[←add_assoc,←mul_assoc]
  rfl

end MyNat
