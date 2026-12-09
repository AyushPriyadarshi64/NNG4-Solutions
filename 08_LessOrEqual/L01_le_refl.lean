namespace MyNat

theorem le_refl (x : ℕ) : x ≤ x := by
  use 0
  rw[add_zero]
  rfl

end MyNat
