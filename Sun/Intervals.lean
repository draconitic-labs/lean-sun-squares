module

public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Data.Nat.Find

/-!
# Approximating integers by a binary form in a progression

Round down in the long direction, then up in the short direction. For
X large, the resulting second coordinate V satisfies V² ≤ C U. We give
the fourth-power version of the gap estimate to stay over the naturals.
-/

public section
namespace Sun

/-- Round the square root down in the progression a, a+m, ... . -/
private theorem step {A m X a : ℕ} (hA : 0 < A) (hm : 0 < m) (ha : A*a^2 ≤ X) :
    ∃ u, a ≤ u ∧ u ≡ a [MOD m] ∧ A*u^2 ≤ X ∧ X < A*(u+m)^2 := by
  have ex : ∃ k : ℕ, X < A*(a+m*k)^2 := by
    refine ⟨X+1,?_⟩
    have t := Nat.mul_le_mul_right (X+1) (show 1 ≤ m from hm)
    simp only [one_mul] at t
    have e := Nat.le_self_pow (by decide : 2 ≠ 0) (a+m*(X+1))
    have r := Nat.mul_le_mul_right ((a+m*(X+1))^2) (show 1 ≤ A from hA)
    simp only [one_mul] at r
    omega
  have h := Nat.find_spec ex
  cases hk : Nat.find ex with
  | zero =>
    rw [hk] at h
    simp at h
    omega
  | succ k =>
    have e := Nat.find_min ex (show k < Nat.find ex by omega)
    refine ⟨a+m*k,by omega,Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _),
      le_of_not_gt e,?_⟩
    rw [hk,mul_add,mul_one,← add_assoc] at h
    exact h

/-- The large coordinate can dominate the small one by any fixed factor. -/
theorem approximate {m q T : ℕ} (hm : 0 < m) (hq : 0 < q) (hT : 0 < T)
    (w L R : ℕ) :
    ∃ C X₀ : ℕ, ∀ X ≥ X₀, ∃ U V : ℕ,
      U ≡ 1 [MOD m] ∧ V ≡ w [MOD m] ∧ L < U ∧ R * V < U ∧
      X < T*(q*U^2+V^2) ∧ (T*(q*U^2+V^2)-X)^4 ≤ C*X := by
  let A := T*q
  let c := m+w
  let B := 2*(A*(2*m+m^2)+c^2)
  let a := 1+m*(L+R^2*B)
  have hA : 0 < A := Nat.mul_pos hT hq
  have ha : L+R^2*B < a := by
    have h := Nat.mul_le_mul_right (L+R^2*B) (show 1 ≤ m from hm)
    simp only [one_mul] at h
    unfold a
    omega
  refine ⟨(2*T*c)^4 * B^2,A*a^2,?_⟩
  intro X hX
  obtain ⟨U,hU,rU,lo,hi⟩ := step hA hm hX
  have u : 1 ≤ U := by omega
  let D := X-A*U^2
  have d : X = A*U^2+D := (Nat.add_sub_of_le lo).symm
  obtain ⟨v,_,rv,hv,ev⟩ := step hT hm (show T*0^2 ≤ D by simp)
  let V := v+c
  have eq : T*(q*U^2+V^2) = A*U^2+T*V^2 := by unfold A; ring
  have vs : V^2 ≤ B*U := by
    have h₁ := Nat.mul_le_mul_right (v^2) (show 1 ≤ T from hT)
    simp only [one_mul] at h₁
    have h₂ := Nat.mul_le_mul_left (A*m^2) u
    have h₃ := Nat.mul_le_mul_left (c^2) u
    simp only [mul_one] at h₂ h₃
    unfold B V
    nlinarith only [h₁,h₂,h₃,d,hi,hv,sq_nonneg ((v : ℤ) - c)]
  refine ⟨U,V,rU.trans (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)),?_,
    by omega,?_,?_,?_⟩
  · simpa [V,c] using (rv.add ((Nat.modulus_modEq_zero (n:=m)).add_right w))
  · have h := calc
      (R*V)^2 = R^2*V^2 := mul_pow _ _ _
      _ ≤ R^2*(B*U) := Nat.mul_le_mul_left _ vs
      _ = R^2*B*U := by ring
      _ < U*U := Nat.mul_lt_mul_of_pos_right (by omega) u
      _ = U^2 := (sq _).symm
    exact lt_of_not_ge (fun g => h.not_ge (Nat.pow_le_pow_left g _))
  · rw [eq]
    have v₀ : v + m ≤ V := by unfold V c; omega
    have f := Nat.mul_le_mul_left T (Nat.pow_le_pow_left v₀ 2)
    omega
  · have b : T*(q*U^2+V^2)-X ≤ 2*T*c*V := by
      rw [eq]
      apply Nat.sub_le_iff_le_add.mpr
      unfold V
      nlinarith only [d,hv,Nat.zero_le (T*c^2)]
    have h := Nat.mul_le_mul_right (U^2) (show 1 ≤ A from hA)
    simp only [one_mul] at h
    calc
      _ ≤ (2*T*c*V)^4 := Nat.pow_le_pow_left b 4
      _ = (2*T*c)^4 * (V^2)^2 := by ring
      _ ≤ (2*T*c)^4 * (B*U)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vs _)
      _ = (2*T*c)^4 * B^2 * U^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end Sun
