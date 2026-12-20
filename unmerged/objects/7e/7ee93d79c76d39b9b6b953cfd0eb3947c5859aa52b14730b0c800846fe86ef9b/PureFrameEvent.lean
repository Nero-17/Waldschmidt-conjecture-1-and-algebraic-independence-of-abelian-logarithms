import Q484.JointCrystal.PureFrameActive
import Q484.MixedFull.ProductJet
import Q484.Quant.Galois
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {I L F U : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    {d N : ℕ} [NeZero N]

theorem pureFrameEvent (τ : F →ₐ[ℚ] ℂ) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (A : FrameForms K d) (E : I → EllipticChart K) (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ :  ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hY : ∀ i j, τ (algebraMap L F (Y i j)) = (E i).Y ((E i).q i j))
    (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (hg : ∀ i j l, A.γ i j (symbolDirections M l) =
      τ (algebraMap L F ((a l).alpha i j)) - (E i).ζ ((E i).q i j) * τ (algebraMap L F ((a l).z i)) +
        (E i).q i j * τ (algebraMap L F ((a l).t i)))
    (event : (F ≃ₐ[L] F) → Prop)
    (π : (F ≃ₐ[L] F) → Equiv.Perm (Fin d → ZMod N))
    (grid : (Fin d → ZMod N) → Fin d → ℝ)
    (ok : (Fin d → ZMod N) → Prop) (V : (Fin d → ZMod N) → Values (F:=F) K)
    {Ω : Set (Fin d → ℝ)} {η radius B : ℝ} (hη : 0 < η) (hr : 0 ≤ radius)
    (hb : generatorBalls (A.manyChart E) Ω η radius B)
    (hv : ∀ g, event g → ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π g y)) Ωᶜ →
      GridManyValues (orbitEmbedding τ g).toRingHom (V y) A E (fun j => (grid (π g y) j : ℂ)))
    (q : U → MvPolynomial (Unit × P K) L) (degree J : ℕ) (bound : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ degree)
    (hc : ∀ u (σ : L →+* ℂ) j, ‖σ ((q u).coeff j)‖ ≤ bound) :
    let coeff := fun u y => jetAtPoint (denom K) (fun i => frameManyW g₂ Y (a i)) q
      (point (ok y) (V y)) u
    let base := fun u => productJet J (fun y : Multiplicative (Fin d → ZMod N) => coeff u y.toAdd)
    ∀ g, event g → ∀ u,
      ∃ (p : MvPolynomial (Unit × P K) F) (b : (Fin d → ZMod N) → (Fin d → ℕ) → F),
        base u = shiftedJet (jetIndices d J) (globalJetOrder (Fin d → ZMod N) d J) 1 b ∧
        p.totalDegree ≤ degree ∧
        (∀ (ψ : F →+* ℂ) j, ‖ψ (p.coeff j)‖ ≤ bound) ∧
        ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π g y)) Ωᶜ →
          ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J →
          (orbitEmbedding τ g).toRingHom (b y k) =
            holoMultiDeriv (symbolDirections M) k
              (conjugatePolynomial (orbitEmbedding τ g).toRingHom p (A.manyChart E))
              (fun j => (grid (π g y) j : ℂ)) / ∏ j, ((k j).factorial : ℂ) := by
  intro coeff base g he u
  refine ⟨MvPolynomial.map (algebraMap L F) (q u), coeff u, rfl, ?_, ?_, ?_⟩
  · refine le_trans ?_ (hd u)
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m hm
    apply le_totalDegree (p := q u)
    rw [mem_support_iff,coeff_map] at hm
    exact mem_support_iff.mpr (fun h => hm (by rw [h,map_zero]))
  · intro ψ j
    rw [coeff_map]
    exact hc u (ψ.comp (algebraMap L F)) j
  · have hg' (b : L) : (orbitEmbedding τ g).toRingHom (algebraMap L F b) = τ (algebraMap L F b) :=
      congrArg τ (g.commutes b)
    intro y hy hdist k _
    exact pureFrameActive (orbitEmbedding τ g).toRingHom g₂ Y a A E M
      (by simpa only [hg'] using h₂) (by simpa only [hg'] using hY)
      (by simpa only [hg'] using hx) (by simpa only [hg'] using hz)
      (by simpa only [hg'] using ht) (by simpa only [hg'] using hg)
      grid (π g) ok V hη hr hb (hv g he) q u y hy hdist k

#print axioms pureFrameEvent
end Q484.JointCrystal
