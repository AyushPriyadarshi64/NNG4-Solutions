namespace MyNat

theorem le_total (x y : ℕ) : x ≤ y ∨ y ≤ x := by
  induction y with d hd
  right
  apply zero_le
  cases hd with h1 h2
  left
  cases h1 with c hc
  rw[hc]
  use succ c
  rw [add_succ]
  rfl
  cases h2 with e he
  cases e with f
  left
  rw[he]
  rw[add_zero]
  use succ 0
  rw[add_succ,add_zero]
  rfl
  right
  rw[he]
  use f
  rw[add_succ,succ_add]
  rfl

end MyNat
