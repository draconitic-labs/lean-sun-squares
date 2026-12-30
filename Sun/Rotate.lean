module

public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Zify

/-!
# Multiplying representations of a binary form

The two signs in the identity for (M²+q m²)(q u²+v²) give new pairs.
For large enough M, both pairs have slope strictly between y and z.
-/

@[expose] public section

namespace Sun

def Pair (q y z N u v : ℕ) : Prop :=
  0 < u ∧ y*u < v ∧ v < z*u ∧ q*u^2 + v^2 = N

theorem Pair.bounded {q y z N u v : ℕ} (h : Pair q y z N u v) (hq : 0 < q) :
    u ≤ N ∧ v ≤ N := by
  have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) u
  have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) v
  have h₃ := Nat.mul_le_mul_right (u^2) (show 1 ≤ q from hq)
  have := h.2.2.2
  simp only [one_mul] at h₃
  omega

theorem Pair.rotate {q y z N u v m M : ℕ} (h : Pair q y z N u v) (hq : 0 < q)
    (big : (q+y+z+2)*(m*N) < M) :
    Pair q y z ((M^2+q*m^2)*N) (M*u + m*v) (M*v - m*q*u) ∧
    Pair q y z ((M^2+q*m^2)*N) (M*u - m*v) (M*v + m*q*u) := by
  obtain ⟨hu,hv⟩ := h.bounded hq
  obtain ⟨pu,lo,hi,n⟩ := h
  have L := Nat.mul_le_mul_left M (show y*u+1 ≤ v from lo)
  have H := Nat.mul_le_mul_left M (show v+1 ≤ z*u from hi)
  have P := Nat.mul_le_mul_left M (show 1 ≤ u from pu)
  simp only [mul_add,mul_one] at L H P
  have A := Nat.mul_le_mul_left (m*q) hu
  have B := Nat.mul_le_mul_left (y*m) hv
  have C := Nat.mul_le_mul_left (z*m) hv
  have D := Nat.mul_le_mul_left m hv
  have foo : y*(M*u + m*v) + m*q*u < M*v := by
    nlinarith only [big,L,A,B,Nat.zero_le (z*m*N),Nat.zero_le (m*N)]
  have bar : M*v + m*q*u + z*(m*v) < z*(M*u) := by
    nlinarith only [big,H,A,C,Nat.zero_le (y*m*N),Nat.zero_le (m*N)]
  have X : m*v < M*u := by
    simp only [add_mul] at big
    omega
  have Y : m*q*u ≤ M*v := by omega
  constructor
  · refine ⟨by omega,by omega,?_,?_⟩
    · have : M*v < z*(M*u + m*v) := by
        nlinarith only [bar,Nat.zero_le (m*q*u),Nat.zero_le (z*(m*v))]
      omega
    rw [← n]
    zify [Y]
    ring
  · refine ⟨by omega,?_,?_,?_⟩
    · have : y*(M*u-m*v) ≤ y*(M*u + m*v) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Nat.mul_sub]
      omega
    rw [← n]
    zify [X.le]
    ring

private theorem near {M C a b r s : ℕ} (far : 2*C < M)
    (e : M*a ≤ r+C) (f : r ≤ M*a+C) (g : M*b ≤ s+C) (h : s ≤ M*b+C)
    (same : r=s) : a=b := by
  rcases lt_trichotomy a b with h₁|h₁|h₁
  · have w := Nat.mul_le_mul_left M (show a+1 ≤ b from h₁)
    rw [mul_add,mul_one] at w
    omega
  · exact h₁
  have w := Nat.mul_le_mul_left M (show b+1 ≤ a from h₁)
  rw [mul_add,mul_one] at w
  omega

/-- Rotate all pairs in one direction, and one pair in the other direction.
The new first coordinates fall within mN of the scaled old ones. -/
theorem extend {q y z N m M k : ℕ} (hq : 0 < q) (hm : 0 < m)
    (big : (q+y+z+2)*(m*N) < M)
    {u v : Fin (k+1) → ℕ} (inj : Function.Injective u)
    (h : ∀ i, Pair q y z N (u i) (v i)) :
    ∃ a b : Fin (k+2) → ℕ, Function.Injective a ∧
    ∀ i, Pair q y z ((M^2+q*m^2)*N) (a i) (b i) := by
  let a : Fin (k+1) → ℕ := fun i => M*u i + m*v i
  let b : Fin (k+1) → ℕ := fun i => M*v i - m*q*u i
  let x := M*u 0 - m*v 0
  let w := M*v 0 + m*q*u 0
  have d (i) := Nat.mul_le_mul_left m ((h i).bounded hq).2
  have far : 2*(m*N) < M := by rw [add_mul] at big; omega
  have ainj : Function.Injective a := by
    intro i j eq
    have := d i
    have := d j
    apply inj
    exact near (r:=a i) (s:=a j) far (by unfold a; omega) (by unfold a; omega)
      (by unfold a; omega) (by unfold a; omega) eq
  have nx : x ∉ Set.range a := by
    rintro ⟨i,e⟩
    have := d i
    have := d 0
    have g := near (a:=u i) (b:=u 0) (r:=a i) (s:=x) far
      (by unfold a; omega) (by unfold a; omega)
      (by unfold x; omega) (by unfold x; omega) e
    have vi := (h i).2.1
    have pi : 0 < m*v i := Nat.mul_pos hm (by omega)
    unfold a x at e
    rw [g] at e
    omega
  refine ⟨Fin.cons x a,Fin.cons w b,Fin.cons_injective_of_injective nx ainj,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa [x,w] using ((h 0).rotate hq big).2
  | succ j => simpa [a,b] using ((h j).rotate hq big).1

end Sun
