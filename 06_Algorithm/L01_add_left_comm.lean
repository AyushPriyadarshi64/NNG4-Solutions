namespace MyNat

theorem add_left_comm (a b c : ℕ) : a + (b + c) = b + (a + c) := by
  rw[←add_assoc,add_comm a b,add_assoc]
  rfl

end MyNat
