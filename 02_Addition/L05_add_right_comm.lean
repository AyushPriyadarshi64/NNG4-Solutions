namespace MyNat

theorem add_right_comm (a b c : ℕ) : a + b + c = a + c + b := by
  nth_rewrite 2 [add_assoc]
  nth_rewrite 4 [add_comm]
  nth_rewrite 1 [add_assoc]
  rfl

end MyNat
