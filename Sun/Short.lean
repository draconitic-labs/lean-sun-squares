module

public import Sun.Many
public import Sun.Intervals

/-!
# Short intervals with many representations

Prepare k+1 representations of a fixed multiplier T, all at steep slopes.
Multiplication by a single value of q U² + V² then produces the desired
representations for every U large enough compared with V.
-/

public section
namespace Sun

private theorem multiplier {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (k : ℕ) :
    ∃ T : ℕ, 0 < T ∧ T ≡ 1 [MOD m] ∧
      ∃ a b : Fin (k+1) → ℕ, Function.Injective a ∧
        ∀ i, Pair q q (q+2) T (a i) (b i) := by
  -- Use m as the first coordinate and qm+1 as the second.
  let d := q*m+1
  have r : q*m^2+d^2 ≡ 1 [MOD m] := by
    have t := Nat.modulus_modEq_zero (n:=m)
    simpa [d] using ((t.pow 2).mul_left q).add (((t.mul_left q).add_right 1).pow 2)
  have h : q*m < d := by unfold d; omega
  have g : d < (q+2)*m := by unfold d; rw [add_mul]; omega
  obtain ⟨T,rT,a,b,inj,hh⟩ := repeat_pair hm hq hm h g r k
  refine ⟨T,?_,rT,a,b,inj,hh⟩
  have := ((hh 0).bounded hq).1
  exact (hh 0).1.trans_le this

private theorem apply_pair {U V T q a b : ℕ} (hq : 0 < q)
    (h : Pair q q (q+2) T a b) (far : 2*T*V < U) :
    U ≤ q*a*U+b*V ∧ q*a*U+b*V < b*U-a*V ∧
      q*(b*U-a*V)^2 + (q*a*U+b*V)^2 = T*(q*U^2+V^2) := by
  obtain ⟨ha,hb⟩ := h.bounded hq
  obtain ⟨pa,lo,_,r⟩ := h
  have big : q*a*U+b*V+a*V < b*U := by
    have h₁ := Nat.mul_le_mul_right U (show q*a+1 ≤ b from lo)
    have h₂ := Nat.mul_le_mul_right V ha
    have h₃ := Nat.mul_le_mul_right V hb
    nlinarith only [h₁,h₂,h₃,far]
  have qa : 1 ≤ q*a := Nat.mul_pos hq pa
  have h₀ := Nat.mul_le_mul_right U qa
  simp only [one_mul] at h₀
  refine ⟨by omega,by omega,?_⟩
  have t : a*V ≤ b*U := by omega
  rw [← r]
  zify [t]
  ring

private theorem separate {U V T q k : ℕ} (hq : 0 < q)
    {a b : Fin (k+1) → ℕ} (inj : Function.Injective a)
    (h : ∀ i, Pair q q (q+2) T (a i) (b i)) (far : 2*T*V < U) :
    Function.Injective (fun i => b i*U-a i*V) := by
  have sep {i j} (lt : b i < b j) : b i*U-a i*V < b j*U-a j*V := by
    have t := Nat.mul_le_mul_right U (show b i+1 ≤ b j from lt)
    rw [add_mul,one_mul] at t
    have s := Nat.mul_le_mul_right V ((h j).bounded hq).1
    rw [mul_assoc] at far
    omega
  intro i j eq
  change b i*U-a i*V = b j*U-a j*V at eq
  have e : b i = b j := le_antisymm
    (le_of_not_gt (fun l => (sep l).ne eq.symm))
    (le_of_not_gt (fun l => (sep l).ne eq))
  have eqi := (h i).2.2.2
  have eqj := (h j).2.2.2
  rw [e] at eqi
  exact inj (Nat.pow_left_injective (by decide : 2 ≠ 0)
    (Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel (eqi.trans eqj.symm))))

/-- In every fixed progression, numbers with at least k+1 representations
occur in all sufficiently large intervals (X, X + (C X)^(1/4)]. The lower
bound L on all four coordinates may be fixed in advance. -/
theorem short_intervals (m : ℕ) (hm : 0 < m) (n L k : ℕ) :
    ∃ C X₀ : ℕ, ∀ X ≥ X₀, ∃ N : ℕ, X < N ∧ (N-X)^4 ≤ C*X ∧ N ≡ n [MOD m] ∧
      ∃ x y z w : Fin (k+1) → ℕ, Function.Injective x ∧
        ∀ i, L < w i ∧ w i < x i ∧ x i < y i ∧ y i < z i ∧
          Good N (x i) (y i) (z i) (w i) := by
  obtain ⟨x,y,z,d,s,hx,hy,hd,hz,e,r⟩ := every_progression m hm n 0
  let q := x^2+y^2+z^2
  have pq : 0 < q := by unfold q; positivity
  obtain ⟨T,hT,rT,a,b,inj,h⟩ := multiplier pq hm k
  obtain ⟨C,X₀,cover⟩ := approximate hm pq hT d L (2*T)
  refine ⟨C,X₀,?_⟩
  intro X hX
  obtain ⟨U,V,rU,rV,l,far,gt,gap⟩ := cover X hX
  let u := fun i => b i*U-a i*V
  let v := fun i => q*a i*U+b i*V
  refine ⟨_,gt,gap,?_,fun i => x*u i,fun i => y*u i,fun i => z*u i,v,?_,?_⟩
  · have h₁ := rT.mul (((rU.pow 2).mul_left q).add (rV.pow 2))
    have h₂ : T*(q*U^2+V^2) ≡ q+d^2 [MOD m] := by simpa using h₁
    exact h₂.trans r
  · exact fun _ _ f => separate pq inj h far (Nat.eq_of_mul_eq_mul_left hx f)
  intro i
  have hs : U ≤ v i ∧ v i < u i ∧ q*(u i)^2+(v i)^2 = T*(q*U^2+V^2) :=
    apply_pair pq (h i) far
  obtain ⟨hu,lt,g⟩ := hs
  have pu : 0 < u i := by omega
  have bound : u i ≤ x*u i := by
    simpa using Nat.mul_le_mul_right (u i) (show 1 ≤ x from hx)
  refine ⟨l.trans_le hu,lt.trans_le bound,Nat.mul_lt_mul_of_pos_right hy pu,
    Nat.mul_lt_mul_of_pos_right (hd.trans hz) pu,?_,?_⟩
  · rw [← g]
    unfold q
    ring
  · refine ⟨s*(u i)^2,?_⟩
    calc
      (x*u i)^4 + 1680*(y*u i)^3*(z*u i) =
          (x^4 + 1680*y^3*z)*(u i)^4 := by ring
      _ = _ := by rw [e]; ring

end Sun
