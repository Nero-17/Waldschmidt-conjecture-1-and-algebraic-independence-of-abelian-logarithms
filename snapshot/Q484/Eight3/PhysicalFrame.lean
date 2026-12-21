import Q484.Signed.CMPhysicalIndependent
import Q484.Eight3.Combined

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmFamilyPhysicalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def IsPhysicalCMFrame {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (frame : ((Σ i, ι i) → K) → MarkIndex (Σ i, ι i) (PairIndex (Σ i, ι i)) → K) : Prop :=
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∃ m : ℕ, 0 < m ∧
      ∃ d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (R i).good (m • w) (d i w)) ∧
        let P := fun a : Σ i, ι i => (D a.1).isog.φ
          (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2))
        let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
        ∃ S : (Σ i, ι i) → Fˣ, ∃ A y : PairIndex (Σ i, ι i) → Fˣ,
          (∀ a, ((S a : F) : K) = cmFibreS E' (P a)) ∧
          (∀ i (a c : ι i), (A ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)) : F) =
            d i (v i a + v i c)) ∧
          (∀ e, e.val.1.1 ≠ e.val.2.1 → ((A e : F) : K) = cmFibreS E' (P e.val.1 + P e.val.2)) ∧
          (∀ e, ((y e : F) : K) = cmFibreS E' (P e.val.2) * ((A e : F) : K) /
            ((d e.val.1.1 (v e.val.1.1 e.val.1.2) : K) * (d e.val.2.1 (v e.val.2.1 e.val.2.2) : K))) ∧
          ∀ chi, frame chi = projectMarks (cmReceivingFrame g
              (bernardiSum (sigma_formal_chart_exists E' h1' h3').choose) Q chi
              (fun a => ((S a : F) : K)) (fun a => (d a.1 (v a.1 a.2) : K))
              (fun e => ((A e : F) : K)) (E'.a₂ / 3))

set_option maxHeartbeats 6000000 in
theorem cm_physical_frame {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (hP : LinearIndependent ℚ (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2)))))
    (H : ∀ i, Sym2 (ι i) → K)
    (hH : ∀ i a c, H i s(a,c) = heightPolar ((D i).result g hg ha' h1' h3').height (v i a) (v i c)) :
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∃ frame : ((Σ i, ι i) → K) → MarkIndex (Σ i, ι i) (PairIndex (Σ i, ι i)) → K,
      IsPhysicalCMFrame W p K F E' D g hg ha' h1' h3' v frame ∧
      (∀ chi U, HasMarkedGrids U (frame chi) →
        AlgebraicIndependent F (fun a : Σ i, ι i ⊕ Sym2 (ι i) =>
          Sum.elim ((R a.1).q ∘ v a.1) (H a.1) a.2)) := by
  intro R
  obtain ⟨m,hm,all⟩ := cm_physical_independent W p K F E' D g hg ha' h1' h3' v hP
  obtain ⟨d,good,rest⟩ := all m hm dvd_rfl
  let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
  obtain ⟨S,A,y,hs,ha,hcross,hy,finish⟩ := rest
  let frame : ((Σ i, ι i) → K) → MarkIndex (Σ i, ι i) (PairIndex (Σ i, ι i)) → K := fun chi =>
    projectMarks (cmReceivingFrame g
              (bernardiSum (sigma_formal_chart_exists E' h1' h3').choose) Q chi
              (fun a => ((S a : F) : K)) (fun a => (d a.1 (v a.1 a.2) : K))
              (fun e => ((A e : F) : K)) (E'.a₂ / 3))
  exact ⟨frame, ⟨m,hm,d,good,S,A,y,hs,ha,hcross,hy,fun _ => rfl⟩,
    fun chi U levels => finish H chi U hH levels⟩

end Q484.Signed
