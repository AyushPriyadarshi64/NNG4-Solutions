namespace MyNat

theorem le_trans (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  cases hxy with a ha
  cases hyz with b hb
  use (a+b)
  rw[hb,ha]
  rw[add_assoc]
  rfl

end MyNat
