import Q484.SignedFull.CMGridRay47
import Q484.SignedFull.CMGridMarked42
import Q484.Signed.SigmaBernardiNonzero

namespace Q484.Signed
open Q484.Main Q484.Readout Q484.Criterion
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance joint54Prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 4000000

theorem cmGridJoint54 {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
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
    (raw :
    let R := fun i => (D i).result g hg ha' h1' h3'
    ∀ m : ℕ, 0 < m →
      ∀ d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (R i).good (m • w) (d i w)) →
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
          (d i w : K) ≠ 0 ∧ bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
            (((R i).l : K) * (R i).q (m • w)) ≠ 0) →
        let P := fun a : Σ i, ι i => (D a.1).isog.φ
          (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2))
        let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
        ∀ A : PairIndex (Σ i, ι i) → Fˣ,
          (∀ i (a c : ι i), (A ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)) : F) =
            d i (v i a + v i c)) →
          (∀ e, e.val.1.1 ≠ e.val.2.1 → ((A e : F) : K) = cmFibreS E' (P e.val.1 + P e.val.2)) →
          (∀ a, cmFibreS E' (P a) ≠ 0) →
          (∀ e : PairIndex (Σ i, ι i), e.val.1.1 ≠ e.val.2.1 →
            ‖((A e : F) : K) / (Q e.val.1 + Q e.val.2)‖ = 1) →
          let chart := (sigma_formal_chart_exists E' h1' h3').choose
          ∃ U, HasMarkedGrids U (projectMarks
            (cmReceivingFrame g (bernardiSum chart) Q (cmZeta E' chart ∘ Q)
              (fun a => cmFibreS E' (P a))
              (fun a => (d a.1 (v a.1 a.2) : K))
              (fun e => ((A e : F) : K)) (E'.a₂ / 3)))) :
    CMFiniteGridTests W p K F E' D g hg ha' h1' h3' v := by
  let R := fun i => (D i).result g hg ha' h1' h3'
  choose k hk hsafe using fun i => (R i).uniform_nonzero
  obtain ⟨N,hN,ray⟩ := cmGridRay47 W p K F E' D g hg ha' h1' h3' v hP
  apply cmGridMarked42 W p K F E' D g hg ha' h1' h3' v
  intro _ n hn
  let m := n * N * ∏ i, k i
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hn hN)
    (Finset.prod_pos (fun i _ => hk i))
  have base : n * N ∣ m := dvd_mul_right _ _
  have divN : N ∣ m := (dvd_mul_left _ _).trans base
  refine ⟨m, hm, (dvd_mul_right _ _).trans base, ?_⟩
  intro d good
  have safe := fun i a b w h => hsafe i m
    ((Finset.dvd_prod_of_mem k (Finset.mem_univ i)).trans (dvd_mul_left _ (n * N)))
    (w) (d i w) (good i a b w h)
  dsimp only
  intro A ha cross nz
  apply raw m hm d good safe A ha cross nz
  intro e he
  rw [cross e he, bernardi_short_nsmul, bernardi_short_nsmul, map_nsmul, map_nsmul]
  exact ray m hm divN e.val.1 e.val.2

#print axioms cmGridJoint54
end Q484.Signed
