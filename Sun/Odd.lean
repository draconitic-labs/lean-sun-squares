module

public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# Three squares modulo odd prime powers

Starting with a representation of −1 by two squares modulo a prime,
we increase the modulus by scaling both coordinates at once.
-/

public section

namespace Sun

open Nat

private theorem lift_pair {m a b : ℕ} (hm : Odd m) (h : m ∣ a^2 + b^2 + 1) :
    ∃ x y : ℕ, m^2 ∣ x^2 + y^2 + 1 := by
  obtain ⟨u, hu⟩ := hm
  let d := u + 1
  let s := a^2 + b^2 + 1
  let t := 1 + d * s
  refine ⟨a * t, b * t, ?_⟩
  have hd : m^2 ∣ m * s := by
    rw [sq]
    exact Nat.mul_dvd_mul_left m h
  have step : (a*t)^2 + (b*t)^2 + 1 + m*s = s^2 * (2*d + (a^2 + b^2)*d^2) := by
    unfold t d s
    rw [hu]
    ring
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [step]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _

private theorem minus_one {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    ∃ x y : ℕ, p^k ∣ x^2 + y^2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k ih =>
    by_cases h : k = 0
    · obtain ⟨a,b,v,_,_,e⟩ := Int.exists_sq_add_sq_add_one_eq_mul p
      exact ⟨a,b,by rw [e,h]; simp⟩
    obtain ⟨a,b,e⟩ := ih
    obtain ⟨x,y,f⟩ := lift_pair ((show Odd (p^k) from ho.pow)) e
    refine ⟨x,y,dvd_trans ?_ f⟩
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)

/-- Over an odd prime power every residue is a sum of three squares. -/
theorem three_odd {p : ℕ} (hp : p.Prime) (ho : Odd p) (k n : ℕ) :
    ∃ x y w : ℕ, x^2 + y^2 + w^2 ≡ n [MOD p^k] := by
  obtain ⟨a,b,h⟩ := minus_one hp ho k
  let m := p^k
  obtain ⟨u,hu⟩ := (show Odd (p^k) from ho.pow)
  let d := u + 1
  have hd : 2*d = m+1 := by unfold d m; omega
  obtain ⟨v,hv⟩ : ∃ v : ℕ, n + m = v + 1 := ⟨n + m - 1, by
    have : 0 < m := pow_pos hp.pos _
    omega⟩
  refine ⟨d*(v+2), d*a*v, d*b*v, ?_⟩
  have h₁ : (m+1)^2 ≡ 1 [MOD m] := by
    simpa using ((Nat.modulus_modEq_zero (n:=m)).add_right 1).pow 2
  have h₂ : v+1 ≡ n [MOD m] := by
    rw [← hv]
    simp
  have h₃ : d^2 * v^2 * (a^2 + b^2 + 1) ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)
  calc
    (d*(v+2))^2 + (d*a*v)^2 + (d*b*v)^2 =
        (m+1)^2 * (v+1) + d^2 * v^2 * (a^2 + b^2 + 1) := by rw [← hd]; ring
    _ ≡ 1 * n + 0 [MOD m] := (h₁.mul h₂).add h₃
    _ = n := by simp

end Sun
