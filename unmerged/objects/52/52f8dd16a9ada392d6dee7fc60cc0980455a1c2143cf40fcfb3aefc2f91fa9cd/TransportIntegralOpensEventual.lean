import Q484.CrystalFull.TransportIntegralOpensClear
import Q484.CrystalFull.TransportOpenFinite
import Q484.CrystalFull.TransportOpenBezoutLift
namespace Q484.Crystal
open Filter
set_option maxHeartbeats 1800000

theorem transport_integral_opens_eventual (O : Type*) [CommRing O] [IsLocalRing O]
    {M : Type*} [Field M] [Algebra O M] {A : Type*} [CommRing A]
    (x y : M) (hy : y ≠ 0) (a₁ a₂ a₃ a₄ a₆ : O)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap O M a₁ * x * y + algebraMap O M a₃ * y -
      algebraMap O M a₂ * x ^ 2 - algebraMap O M a₄ * x - algebraMap O M a₆)
    (u w : M) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ (f : R →+* A), Function.Surjective f →
    RingHom.ker f ≤ Ideal.map (algebraMap O R) (IsLocalRing.maximalIdeal O) →
    ∀ (d e₀ : R) (v : S),
    (1+v.val*y⁻¹)*u ∈ S → (1+v.val*y⁻¹)*w ∈ S → e₀.val*u ∈ R → e₀.val*w ∈ R →
    ∀ v' r : S, 1+v'*z = (1+v*z)*r →
    ∀ᶠ n : ℕ in atTop, ∃ (b : S) (e : R), e.val = y^n*(1+v'.val*y⁻¹)+e₀.val ∧
      IsCoprime z b ∧ (IsCoprime (f (Y*e)) (f d) → IsCoprime (Y*e) d) ∧
      b.val = e.val^3 * z.val^(n*3) ∧ b.val*u ∈ S ∧ b.val*w ∈ S ∧ e.val*u ∈ R ∧ e.val*w ∈ R := by
  intro R S Y z f sur ker d e₀ v hu hw eu ew v' r hr
  have trans (t : M) (ht : (1+v.val*y⁻¹)*t ∈ S) : (1+v'.val*y⁻¹)*t ∈ S := by
    have hh : 1+v'.val*y⁻¹ = (1+v.val*y⁻¹)*r.val := congrArg Subtype.val hr
    rw [hh,mul_right_comm]
    exact S.mul_mem ht r.property
  have h₁ := transport_integral_opens_clear x y hy v'.val e₀.val u w v'.property e₀.property
    (trans u hu) (trans w hw) eu ew
  have h₂ := transport_open_finite O x y hy a₁ a₂ a₃ a₄ a₆ hx3 v'.val e₀.val v'.property e₀.property
  filter_upwards [h₁,h₂] with n hn hf
  obtain ⟨hm,hu',hw',b,hb,hc,hbu,hbw⟩ := hn
  let e : R := ⟨_,hm⟩
  exact ⟨b,e,rfl,hc,transport_open_coprime_map O (Y*e) d (hf e rfl) f sur ker,
    hb,hbu,hbw,hu',hw'⟩

#print axioms transport_integral_opens_eventual
end Q484.Crystal
