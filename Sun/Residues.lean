module

public import Sun.Odd
public import Sun.Two

/-!
# No missing residue class for Sun's 1680 condition

The quartic is an integer square in the conclusion. Only the sum of the four
squares is taken modulo the requested positive integer.
-/

public section
namespace Sun

private theorem same_total {m x y w b x' y' w' b' : ℕ}
    (hx : x ≡ x' [MOD m]) (hy : y ≡ y' [MOD m])
    (hw : w ≡ w' [MOD m]) (hb : b ≡ b' [MOD m]) :
    total x y w b ≡ total x' y' w' b' [MOD m] := by
  have hz : third x y b ≡ third x' y' b' [MOD m] :=
    hb.mul ((hx.pow 2).add ((hb.mul_left 420).mul (hy.pow 3)))
  exact (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).add (hw.pow 2)

/-- The polynomial family itself covers all residues with 4 not dividing n. -/
theorem family {n : ℕ} (hn : ¬ 4 ∣ n) (m : ℕ) (hm : 0 < m) :
    ∃ x y w b : ℕ, total x y w b ≡ n [MOD m] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    rcases hp.eq_two_or_odd' with rfl|h
    · exact at_two hn k
    obtain ⟨x,y,w,e⟩ := three_odd hp h k n
    exact ⟨x,y,w,0,by simpa [total,third] using e⟩
  | coprime r s hr hs co f g =>
    obtain ⟨x,y,w,b,h⟩ := f (by omega)
    obtain ⟨x',y',w',b',h'⟩ := g (by omega)
    obtain ⟨X,hx,kx⟩ := Nat.chineseRemainder co x x'
    obtain ⟨Y,hy,ky⟩ := Nat.chineseRemainder co y y'
    obtain ⟨W,hw,kw⟩ := Nat.chineseRemainder co w w'
    obtain ⟨B,hb,kb⟩ := Nat.chineseRemainder co b b'
    exact ⟨X,Y,W,B,(Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(same_total hx hy hw hb).trans h, (same_total kx ky kw kb).trans h'⟩⟩

theorem above {m : ℕ} (hm : 0 < m) (L a : ℕ) :
    ∃ t : ℕ, L < t ∧ t ≡ a [MOD m] := by
  refine ⟨a+(L+1)*m,?_,Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)⟩
  have h := Nat.mul_le_mul_left (L+1) hm
  omega

/-- Existence with exact quartic constraint and directed inequalities. -/
@[expose] def Hits (m n L : ℕ) : Prop :=
  ∃ x y z w s : ℕ, L < x ∧ x < y ∧ y < w ∧ w < z ∧
    x^4 + 1680*y^3*z = s^2 ∧ x^2 + y^2 + z^2 + w^2 ≡ n [MOD m]

private theorem positive {m : ℕ} (hm : 0 < m) (L n : ℕ) (hn : 0 < n) :
    Hits m n L := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : 4 ∣ n
    · obtain ⟨k, rfl⟩ := hd
      obtain ⟨x,y,z,w,s,hx,hy,hw,hz,e,f⟩ := ih k (by omega) (by omega)
      refine ⟨2*x,2*y,2*z,2*w,4*s,by omega,by omega,by omega,by omega,?_,?_⟩
      · calc
          (2*x)^4 + 1680*(2*y)^3*(2*z) = 16 * (x^4 + 1680*y^3*z) := by ring
          _ = (4*s)^2 := by rw [e]; ring
      · rw [show (2*x)^2 + (2*y)^2 + (2*z)^2 + (2*w)^2 =
            4*(x^2+y^2+z^2+w^2) by ring]
        exact f.mul_left 4
    obtain ⟨x,y,w,b,e⟩ := family hd m hm
    obtain ⟨X,hX,gX⟩ := above hm L x
    obtain ⟨Y,hY,gY⟩ := above hm X y
    obtain ⟨W,hW,gW⟩ := above hm Y w
    obtain ⟨B,hB,gB⟩ := above hm W b
    have pos : 0 < X^2 + 420*B*Y^3 := by
      have : 0 < X := by omega
      positivity
    have bound : W < third X Y B :=
      hB.trans_le (by simpa only [third,mul_one] using Nat.mul_le_mul_left B (show 1 ≤ X^2+420*B*Y^3 from pos))
    exact ⟨X,Y,third X Y B,W,_,hX,hY,hW,bound,quartic X Y B,
      (same_total gX gY gW gB).trans e⟩

/-- Every progression contains arbitrarily large sums with four distinct positive
coordinates satisfying the exact condition in Sun's conjecture. -/
theorem every_progression (m : ℕ) (hm : 0 < m) (n L : ℕ) : Hits m n L := by
  obtain ⟨x,y,z,w,s,hx,hy,hw,hz,e,f⟩ := positive hm L (n+m) (by omega)
  exact ⟨x,y,z,w,s,hx,hy,hw,hz,e,f.trans (Nat.add_modEq_left_iff.mpr (dvd_refl m))⟩

end Sun
