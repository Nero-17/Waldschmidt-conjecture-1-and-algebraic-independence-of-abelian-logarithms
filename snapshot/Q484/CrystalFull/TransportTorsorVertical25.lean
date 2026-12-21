import Q484.CrystalFull.TransportIntegralGlueZero
namespace Q484.Crystal
open MvPolynomial
set_option maxHeartbeats 2400000
variable {O M k : Type*} [CommRing O] [Field M] [Field k] [Algebra O M]

theorem transport_torsor_vertical25
    (ρ : O →+* k) (W T : WeierstrassCurve M) (D U : WeierstrassCurve k)
    (x y c u w r s t z a b p q l : M) (i j m n o c₀ l₀ : k)
    (src : W.toAffine.Equation x y) (hn : y-c ≠ 0)
    (first : chordEquations W x y u w r s)
    (last : chordEquations T t z a b p q) (distinct : n ≠ o)
    (num den : Bool → MvPolynomial Bool O) (X : Bool → M) (Y : Bool → k)
    (xx : X false = r) (xy : X true = s) (yx : Y false = i) (yy : Y true = j)
    (unit : ∀ h, eval Y (MvPolynomial.map ρ (den h)) ≠ 0)
    (tx : t = aeval X (num false) / aeval X (den false))
    (ty : z = aeval X (num true) / aeval X (den true))
    (mx : m = eval Y (MvPolynomial.map ρ (num false)) / eval Y (MvPolynomial.map ρ (den false)))
    (my : n = eval Y (MvPolynomial.map ρ (num true)) / eval Y (MvPolynomial.map ρ (den true))) :
    let S := Algebra.adjoin O ({x/(y-c),(y-c)⁻¹} : Set M)
    let Z : S := ⟨(y-c)⁻¹,Algebra.subset_adjoin (by simp)⟩
    ∀ v : S →+* k, (∀ d, v (algebraMap O S d) = ρ d) → v Z = 0 →
      TransportAt v c c₀ → TransportAt v l l₀ →
      TransportAt v W.a₁ D.a₁ → TransportAt v W.a₂ D.a₂ →
      TransportAt v W.a₃ D.a₃ → TransportAt v W.a₄ D.a₄ → TransportAt v W.a₆ D.a₆ →
      TransportAt v T.a₁ U.a₁ → TransportAt v T.a₂ U.a₂ → TransportAt v T.a₃ U.a₃ →
      TransportAt v u i → TransportAt v w j → TransportAt v a m → TransportAt v b o →
      ∃ d : S, v d ≠ 0 ∧ d.val * (p/(q-l)) ∈ S ∧ d.val * (q-l)⁻¹ ∈ S := by
  intro S Z v hv hz hc hl h₁ h₂ h₃ h₄ h₆ g₁ g₂ g₃ hu hw ha hb
  let X₀ : S := ⟨x/(y-c),Algebra.subset_adjoin (by simp)⟩
  have hZ : TransportAt v (y-c)⁻¹ 0 := by
    rw [← hz]
    exact TransportAt.of_mem v Z
  have hX := TransportAt.origin_zero (W:=W) (D:=D) (x:=x) (y:=y) hc h₁ h₂ h₃ h₄ h₆
    (TransportAt.of_mem v X₀) hZ src
  obtain ⟨hr,hs⟩ := TransportAt.origin (W:=W) (E:=D) hc h₁ h₂ h₃ h₄ h₆ hX hZ hu hw src hn first
  have coords : ∀ h, TransportAt v (X h) (Y h) := by
    rintro (_|_)
    · rwa [xx,yx]
    · rwa [xy,yy]
  have poly (f : MvPolynomial Bool O) :
      TransportAt v (aeval X f) (eval Y (MvPolynomial.map ρ f)) := by
    induction f using MvPolynomial.induction_on with
    | C d =>
      simp only [aeval_C,MvPolynomial.map_C,eval_C]
      rw [← hv d]
      exact TransportAt.of_mem v (algebraMap O S d)
    | add f g hf hg =>
      simp only [map_add]
      exact hf.add hg
    | mul_X f h hf =>
      simp only [map_mul,MvPolynomial.map_X,aeval_X,eval_X]
      exact hf.mul (coords h)
  have ht : TransportAt v t m := by
    rw [tx,mx]
    exact (poly _).div (poly _) (unit false)
  have hzz : TransportAt v z n := by
    rw [ty,my]
    exact (poly _).div (poly _) (unit true)
  have out := TransportAt.infinity (W:=T) (E:=U) hl g₁ g₂ g₃ ht hzz ha hb last distinct
  exact out.1.pair out.2
#print axioms transport_torsor_vertical25
end Q484.Crystal
