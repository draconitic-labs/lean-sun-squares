module

public import Sun.Rotate
public import Sun.Residues

/-!
# Arbitrarily many representations in each progression

The congruence result gives the initial representation. The first three
coordinates will only be scaled together, which preserves the condition.
-/

public section
namespace Sun

theorem repeat_pair {m n q y z t w : ℕ} (hm : 0 < m) (hq : 0 < q)
    (ht : 0 < t) (hy : y*t < w) (hz : w < z*t) (start : q*t^2 + w^2 ≡ n [MOD m]) (k : ℕ) :
    ∃ N : ℕ, N ≡ n [MOD m] ∧ ∃ u v : Fin (k+1) → ℕ, Function.Injective u ∧
      ∀ i, Pair q y z N (u i) (v i) := by
  induction k with
  | zero =>
    refine ⟨q*t^2 + w^2,start,fun _ => t,fun _ => w,?_,?_⟩
    · intro a b _
      exact Fin.ext (by omega)
    · intro i
      exact ⟨ht,hy,hz,rfl⟩
  | succ k ih =>
    obtain ⟨N,hN,u,v,inj,h⟩ := ih
    obtain ⟨M,big,r⟩ := above hm ((q+y+z+2)*(m*N)) 1
    have f : M^2 + q*m^2 ≡ 1 [MOD m] := by
      simpa using (r.pow 2).add (((Nat.modulus_modEq_zero (n:=m)).pow 2).mul_left q)
    refine ⟨(M^2+q*m^2)*N,?_,extend hq hm big inj h⟩
    simpa using f.mul hN

/-- A representation meeting Sun's exact quartic condition. -/
@[expose] def Good (N x y z w : ℕ) : Prop :=
  N = x^2+y^2+z^2+w^2 ∧ IsSquare (x^4 + 1680*y^3*z)

/-- Each residue class modulo m contains a single integer with at least k+1
representations. Every coordinate exceeds L, the four are distinct, and the
first coordinate distinguishes the different representations. -/
theorem many (m : ℕ) (hm : 0 < m) (n L k : ℕ) :
    ∃ N : ℕ, N ≡ n [MOD m] ∧
      ∃ x y z w : Fin (k+1) → ℕ, Function.Injective x ∧
        ∀ i, L < x i ∧ x i < y i ∧ y i < w i ∧ w i < z i ∧
          Good N (x i) (y i) (z i) (w i) := by
  obtain ⟨a,b,c,d,s,ha,hb,hd,hc,e,r⟩ := every_progression m hm n L
  let q := a^2+b^2+c^2
  have pa : 0 < a := by omega
  have pq : 0 < q := by unfold q; positivity
  obtain ⟨N,hN,u,v,inj,h⟩ := repeat_pair (q:=q) (t:=1) (y:=b)
    (z:=c) (w:=d) (n:=n) hm pq (by decide) (by simpa using hd) (by simpa using hc) (by simpa [q] using r) k
  refine ⟨N,hN,fun i => a*u i,fun i => b*u i,fun i => c*u i,v,?_,?_⟩
  · exact fun _ _ eq => inj (Nat.eq_of_mul_eq_mul_left pa eq)
  intro i
  obtain ⟨pu,h₁,h₂,g⟩ := h i
  have ge : a ≤ a*u i := by simpa using Nat.mul_le_mul_left a (show 1 ≤ u i from pu)
  refine ⟨ha.trans_le ge,Nat.mul_lt_mul_of_pos_right hb pu,h₁,h₂,?_,?_⟩
  · rw [← g]
    unfold q
    ring
  · refine ⟨s*(u i)^2,?_⟩
    calc
      (a*u i)^4 + 1680*(b*u i)^3*(c*u i) =
          (a^4 + 1680*b^3*c)*(u i)^4 := by ring
      _ = _ := by rw [e]; ring

end Sun
