namespace MyNat

example (x : ℕ) (h : 0 + x = 0 + y + 2) : x = y + 2 := by
  rw[zero_add,zero_add] at h
  exact h

end MyNat
