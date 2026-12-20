import Q484.CrystalFull.TransportTorsorVertical25
import Q484.CrystalFull.TransportTorsorVeluInfinity24
namespace Q484.Crystal
open MvPolynomial
set_option maxHeartbeats 3000000
theorem transport_vertical_integral25 {O K k M : Type*}
    [CommRing O] [IsDomain O] [Field K] [IsAlgClosed K] [Field k] [IsAlgClosed k]
    [Field M] [Algebra O M] [Algebra K M] [Algebra O K] [IsFractionRing O K]
    (tower : ∀ a : O, algebraMap O M a = algebraMap K M (algebraMap O K a))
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
    (my : n = eval Y (MvPolynomial.map ρ (num true)) / eval Y (MvPolynomial.map ρ (den true))) 
    (sur : Function.Surjective ρ)
    (rank : ∀ d : O, d ≠ 0 → ∀ e : O, ρ e = 0 → ∃ h : ℕ, d ∣ e^h)
    (lift0 : ∃ d : O, algebraMap O M d = c ∧ ρ d = c₀)
    (lift1 : ∃ d : O, algebraMap O M d = l ∧ ρ d = l₀)
    (lift2 : ∃ d : O, algebraMap O M d = W.a₁ ∧ ρ d = D.a₁)
    (lift3 : ∃ d : O, algebraMap O M d = W.a₂ ∧ ρ d = D.a₂)
    (lift4 : ∃ d : O, algebraMap O M d = W.a₃ ∧ ρ d = D.a₃)
    (lift5 : ∃ d : O, algebraMap O M d = W.a₄ ∧ ρ d = D.a₄)
    (lift6 : ∃ d : O, algebraMap O M d = W.a₆ ∧ ρ d = D.a₆)
    (lift7 : ∃ d : O, algebraMap O M d = T.a₁ ∧ ρ d = U.a₁)
    (lift8 : ∃ d : O, algebraMap O M d = T.a₂ ∧ ρ d = U.a₂)
    (lift9 : ∃ d : O, algebraMap O M d = T.a₃ ∧ ρ d = U.a₃)
    (lift10 : ∃ d : O, algebraMap O M d = u ∧ ρ d = i)
    (lift11 : ∃ d : O, algebraMap O M d = w ∧ ρ d = j)
    (lift12 : ∃ d : O, algebraMap O M d = a ∧ ρ d = m)
    (lift13 : ∃ d : O, algebraMap O M d = b ∧ ρ d = o) :
    let S := Algebra.adjoin O ({x/(y-c),(y-c)⁻¹} : Set M)
    let L := Algebra.adjoin K ({x/(y-c),(y-c)⁻¹} : Set M)
    (∃ v : L, (1+v.val*(y-c)⁻¹)*(p/(q-l)) ∈ L ∧ (1+v.val*(y-c)⁻¹)*(q-l)⁻¹ ∈ L) →
    ∃ v : S, (1+v.val*(y-c)⁻¹)*(p/(q-l)) ∈ S ∧ (1+v.val*(y-c)⁻¹)*(q-l)⁻¹ ∈ S := by
  intro S L h
  refine transport_velu_integral_infinity24 tower ρ sur rank x (y-c) p (q-l) h ?_
  intro v hv hz
  have lift (r : M) (t : k) (e : ∃ d : O, algebraMap O M d = r ∧ ρ d = t) :
      TransportAt v r t := by
    obtain ⟨d,rfl,rfl⟩ := e
    rw [← hv d]
    exact TransportAt.of_mem v (algebraMap O S d)
  apply transport_torsor_vertical25 ρ W T D U x y c u w r s t z a b p q l i j m n o c₀ l₀
    src hn first last distinct num den X Y xx xy yx yy unit tx ty mx my v hv hz
  · exact lift _ _ lift0
  · exact lift _ _ lift1
  · exact lift _ _ lift2
  · exact lift _ _ lift3
  · exact lift _ _ lift4
  · exact lift _ _ lift5
  · exact lift _ _ lift6
  · exact lift _ _ lift7
  · exact lift _ _ lift8
  · exact lift _ _ lift9
  · exact lift _ _ lift10
  · exact lift _ _ lift11
  · exact lift _ _ lift12
  · exact lift _ _ lift13
#print axioms transport_vertical_integral25
end Q484.Crystal

