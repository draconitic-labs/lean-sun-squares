module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Parity

/-!
# A family with the exact quartic identity

The third coordinate is a polynomial. For an odd first coordinate, adding
2^(k−1) to that coordinate flips bit k of the sum and fixes all lower bits.
-/

@[expose] public section

namespace Sun

def third (x y b : ℕ) := b * (x^2 + 420*b*y^3)
def total (x y w b : ℕ) := x^2 + y^2 + third x y b ^ 2 + w^2

theorem quartic (x y b : ℕ) :
    x^4 + 1680*y^3*third x y b = (x^2 + 840*b*y^3)^2 := by
  unfold third
  ring

private theorem lift_bit {a n m : ℕ} (h : a ≡ n [MOD m]) :
    a ≡ n [MOD 2*m] ∨ a+m ≡ n [MOD 2*m] := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp h
  rcases Int.even_or_odd z with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · left
    apply Nat.modEq_iff_dvd.mpr
    exact ⟨i, by push_cast; rw [hz]; ring⟩
  · right
    apply Nat.modEq_iff_dvd.mpr
    exact ⟨i, by
      push_cast
      rw [← sub_sub, hz]
      ring⟩

private theorem flip {x : ℕ} (hx : Odd x) (y w b s : ℕ) :
    total (x+4*s) y w b ≡ total x y w b + 8*s [MOD 2*(8*s)] := by
  obtain ⟨r,hr⟩ := hx
  have e : total (x+4*s) y w b = total x y w b + 8*s +
      2*(8*s)*(r+s+third x y b * b*(x+2*s)+4*s*b^2*(x+2*s)^2) := by
    simp only [total, third, hr]
    ring
  rw [e]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

private theorem start {n : ℕ} (hn : ¬ 4 ∣ n) :
    ∃ x y w b : ℕ, Odd x ∧ total x y w b ≡ n [MOD 8] := by
  have h : n%8=1 ∨ n%8=2 ∨ n%8=3 ∨ n%8=5 ∨ n%8=6 ∨ n%8=7 := by omega
  rcases h with e|e|e|e|e|e
  · exact ⟨1,0,0,0,odd_one,show total 1 0 0 0 % 8 = n % 8 from e.symm⟩
  · exact ⟨1,1,0,0,odd_one,show total 1 1 0 0 % 8 = n % 8 from e.symm⟩
  · exact ⟨1,1,1,0,odd_one,show total 1 1 1 0 % 8 = n % 8 from e.symm⟩
  · exact ⟨1,0,2,0,odd_one,show total 1 0 2 0 % 8 = n % 8 from e.symm⟩
  · exact ⟨1,1,2,0,odd_one,show total 1 1 2 0 % 8 = n % 8 from e.symm⟩
  · exact ⟨1,1,2,1,odd_one,show total 1 1 2 1 % 8 = n % 8 from e.symm⟩

private theorem lift {n : ℕ} (hn : ¬ 4 ∣ n) (k : ℕ) :
    ∃ x y w b : ℕ, Odd x ∧ total x y w b ≡ n [MOD 8*2^k] := by
  induction k with
  | zero => simpa using start hn
  | succ k ih =>
    obtain ⟨x,y,w,b,hx,h⟩ := ih
    rw [show 8*2^(k+1) = 2*(8*2^k) by ring]
    rcases lift_bit h with h | h
    · exact ⟨x,y,w,b,hx,h⟩
    refine ⟨x+4*2^k,y,w,b,?_,(flip hx y w b (2^k)).trans h⟩
    obtain ⟨r,e⟩ := hx
    exact ⟨r+2*2^k, by rw [e]; ring⟩

theorem at_two {n : ℕ} (hn : ¬ 4 ∣ n) (k : ℕ) :
    ∃ x y w b : ℕ, total x y w b ≡ n [MOD 2^k] := by
  obtain ⟨x,y,w,b,_,h⟩ := lift hn k
  exact ⟨x,y,w,b,h.of_dvd (dvd_mul_left _ _)⟩

end Sun
