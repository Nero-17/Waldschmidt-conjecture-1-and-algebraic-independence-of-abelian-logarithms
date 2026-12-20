import Q484.SignedFull.CMFrameActual
import Q484.SignedFull.MarkedFamilySupply
import Q484.SignedFull.Family
import Q484.Signed.CMPhysicalIndependent
import Q484.Signed.CMReceivingField
import Q484.Signed.CMResidual

namespace Q484.Signed
open Q484.Main Q484.Readout Q484.Criterion
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance finiteGridCMPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 4000000

def CMFiniteGridTests {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (PairIndex (Σ i, ι i))] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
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
    : Prop :=
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ n ∣ m ∧
      ∀ d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (R i).good (m • w) (d i w)) →
        let P := fun a : Σ i, ι i => (D a.1).isog.φ
          (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2))
        let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
        ∀ (S : (Σ i, ι i) → Fˣ) (A y : PairIndex (Σ i, ι i) → Fˣ),
          (∀ a, ((S a : F) : K) = cmFibreS E' (P a)) →
          (∀ i (a c : ι i), (A ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)) : F) =
            d i (v i a + v i c)) →
          (∀ e, e.val.1.1 ≠ e.val.2.1 → ((A e : F) : K) = cmFibreS E' (P e.val.1 + P e.val.2)) →
          (∀ e, ((y e : F) : K) = cmFibreS E' (P e.val.2) * ((A e : F) : K) /
            ((d e.val.1.1 (v e.val.1.1 e.val.1.2) : K) * (d e.val.2.1 (v e.val.2.1 e.val.2.2) : K))) →
          let chart := (sigma_formal_chart_exists E' h1' h3').choose
          ∃ U, HasMarkedGrids U (projectMarks
            (cmFrameFromFibre g (bernardiSum chart) Q (cmZeta E' chart ∘ Q)
              (fun a => ((S a : F) : K))
              (fun j => ((y j : F) : K)) (E'.a₂ / 3)))

theorem cm_finite_grid_marks {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (PairIndex (Σ i, ι i))] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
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
    (tests : CMFiniteGridTests W p K F E' D g hg ha' h1' h3' v)
    (H : ∀ i, Sym2 (ι i) → K)
    (hH : ∀ i a c, H i s(a,c) = heightPolar ((D i).result g hg ha' h1' h3').height (v i a) (v i c)) :
    AlgebraicIndependent F (fun a : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (((D a.1).result g hg ha' h1' h3').q ∘ v a.1) (H a.1) a.2) := by
  obtain ⟨n,hn,all⟩ := cm_physical_independent W p K F E' D g hg ha' h1' h3' v hP
  obtain ⟨m,hm,hd,supply⟩ := tests n hn
  obtain ⟨d,good,S,A,y,hs,ha,hcross,hy,marks⟩ := all m hm hd
  let chart := (sigma_formal_chart_exists E' h1' h3').choose
  let Q := fun a : Σ i, ι i => (m : K) * (((D a.1).result g hg ha' h1' h3').l *
    ((D a.1).result g hg ha' h1' h3').q (v a.1 a.2))
  letI : Fintype (Σ i, ι i) := Fintype.ofFinite _
  obtain ⟨U,grid⟩ := cmFiniteGrid_of_fibre_grids F g (bernardiSum chart) Q
    (cmZeta E' chart ∘ Q) _ S (fun a => d a.1 (v a.1 a.2)) A y (E'.a₂ / 3)
    hs hy (supply d good S A y hs ha hcross hy)
  exact marks H _ U hH grid

end Q484.Signed
