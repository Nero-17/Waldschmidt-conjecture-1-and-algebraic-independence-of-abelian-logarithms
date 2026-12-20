import Q484.Katz.Entry77FullReadout
import Q484.Katz.Entry77GridNonzero
import Q484.Katz.Entry77CommonDenMass
namespace Q484.Katz
open Q484.JointCrystal Q484.Height IsLocalRing WeierstrassCurve
open scoped Classical
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def Entry77FullFamily {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (ξ₀ : Fin 2 → Fin d → Fin 2 → K) (p : ℝ)
    (ℓ : ℕ) : Prop :=
    let φ := algebraMap F K
    let i := (traceTransportBall K).subtype
    let c := fun _ : Fin 2 => ()
    ∃ u : F, u ≠ 0 ∧ ∃ ρ : ℝ, ‖φ u‖ < ρ ∧ ρ < 1 ∧ Entry77IntegralPath (K:=K) E₀ E₁ u ∧
    let W₀ := jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E₁ u)
    let A := fun _ : Unit => W₀.c₄ * Polynomial.C (12:F)⁻¹
    let B := fun _ : Unit => W₀.c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : (A ()^3-27*B ()^2).eval 0 ≠ 0,
    ∃ E d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧
    ∃ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ u ∧
    (∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∃ cs dir : Fin 5 → traceTransportBall K,
    φ ∘ jetModelCoeffs E₀ = i ∘ cs ∧ φ ∘ jetModelSlope E₀ E₁ u = i ∘ dir ∧
    let J := jetModelFive cs dir
    let U := W₀.map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let V := W₀.map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let J' := J.map (Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) :
      Polynomial (traceTransportBall K) →ₐ[traceTransportBall K] PowerSeries (traceTransportBall K)).toRingHom
    let Z := J'.map (residue (PowerSeries (traceTransportBall K)))
    ∀ n : ℕ, 2 ≤ n → ¬ ℓ ∣ n →
    ∃ (v₀ : killedBy n U.toAffine.Point ≃+ killedBy n Z.toAffine.Point)
      (v₁ : killedBy n V.toAffine.Point ≃+ killedBy n Z.toAffine.Point)
      (B₀ B₁ : Z.toAffine.Point → K),
    JetModelSlopeLaw Z U v₀ B₀ ∧ JetModelSlopeLaw Z V v₁ B₁ ∧
    (∀ t : Z.toAffine.Point, n • t = 0 → t ≠ 0 → ∀ j : Fin 3,
      ‖jetSectionTriple U (jetLabelPoint v₀ t) (B₀ t) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖) ∧
    Nat.card (killedBy n Z.toAffine.Point) = n^2 ∧
    ∀ (I : Type) (source : I → MvPolynomial Entry77Vars F) (J₀ Dmax b₀ : ℕ)
      (W L P A₀ C₁ : ℝ),
    0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ A₀ → 0 ≤ C₁ → (∀ j m, m ∈ (source j).support → ‖φ ((source j).coeff m)‖ ≤ (2:ℝ)^A₀) →
    (∀ j, (source j).totalDegree ≤ Dmax) →
    (∀ j, MvPolynomial.C (b₀ : F) * source j ∈ jetIntegral _ (integralClosure ℤ F).toSubring) →
    let H := fun D : ℕ =>
      ⌈(W*(E*(D+(J₀+1)+1) : ℕ) + 40*(P+(A₀+C₁*((J₀:ℝ)+D))/40))/L⌉₊
    let den := fun D : ℕ => r₀^(D+H D*k)*((H D).factorial*d₀^(H D))
    let cost := fun D : ℕ => (H D:ℝ)*Real.log ((H D:ℝ)+2)+C₀*((D:ℝ)+H D)
    ∃ poly : I → MvPolynomial Entry77Vars F,
      (∀ j, (poly j).totalDegree ≤ Dmax+(Dmax+H Dmax*k)) ∧
      (∀ j, MvPolynomial.C ((b₀*den Dmax:ℕ) : F) * poly j ∈ jetIntegral _ (integralClosure ℤ F).toSubring) ∧
      (∀ j (ψ : F →+* ℂ), simplexMass (MvPolynomial.map ψ (MvPolynomial.C ((b₀*den Dmax:ℕ):F) * poly j)) ≤
        simplexMass (MvPolynomial.map ψ (MvPolynomial.C (b₀:F)*source j)) * Real.exp (2*cost Dmax) * (den Dmax:ℝ)) ∧
      ∀ T' : Fin 2 → Z.toAffine.Point, (∀ j, n • T' j = 0) → (∀ j, T' j ≠ 0) → ∀ j,
      Entry77JetReadout φ Bp U V (fun j => jetLabelPoint v₀ (T' j)) (fun j => jetLabelPoint v₁ (T' j))
      (B₀ ∘ T') (B₁ ∘ T') (φ ((A ()).eval 0)) (φ ((A ()).eval u)) ξ₀ (source j) (poly j) J₀ P C₁

theorem entry77FullFamily {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (ξ₀ : Fin 2 → Fin d → Fin 2 → K) (p : ℝ)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (good : ‖algebraMap F K E₀.Δ‖ = 1) (hp : 1 < p)
    (frames : Entry77Frames (σ:=Fin d) ‖ξ₀‖ E₀ (fun _ : Unit => E₁) (fun _ => Bp)) :
    Entry77FullFamily E₀ E₁ Bp ξ₀ p ℓ := by
  have tail := entry77FullReadout E₀ E₁ Bp ξ₀ p lattice uniform ℓ hπ good hp frames
  unfold Entry77FullFamily
  intro φ i c
  unfold Entry77FullReadout at tail
  obtain ⟨u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,run⟩ := tail
  refine ⟨u,hu,ρ,hr,hr',path,?_⟩
  intro W₀ A B
  refine ⟨h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,?_⟩
  intro J U V J' Z n hn prime
  obtain ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,get⟩ := run n (by omega) prime
  letI : E₀.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    intro hz
    rw [hz,map_zero,norm_zero] at good
    exact zero_ne_one good)⟩
  have card := (entry77GridCenterCount φ lattice uniform E₀ E₁ u hu n (by omega)).2 Z v₀
  obtain ⟨t,ht,nt⟩ := entry77GridNonzero hn card
  refine ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,card,?_⟩
  intro I source J₀ Dmax b₀ W L P A₀ C₁ hW hw hL hl ha hc hq hdeg hb H den cost
  let q := fun j => MvPolynomial.rename entry77JetRename (source j)
  let Q := fun j m => jetManyTransport c A B (entry77Moving (F:=F) m) u (H (q j).totalDegree)
  let poly := fun j => entry77Recombine (q j) (Q j)
  have ready := fun j => get (fun _ => t) (fun _ => ht) (fun _ => nt) (source j)
    J₀ W L P A₀ C₁ hW hw hL hl ha hc (hq j) b₀ (hb j)
  have deg : ∀ j, (q j).totalDegree ≤ Dmax := fun j =>
    (entry77JetRename_degree (source j)).le.trans (hdeg j)
  have common := entry77CommonDenMass q poly b₀ r₀ d₀ k E J₀ Dmax W L P A₀ C₁ C₀ hW hL hc hC deg
    (fun j => (ready j).2.2.2.2.1) (fun j => (ready j).1) (fun j => (ready j).2.2.1)
  refine ⟨poly,?_,fun j => (common j).2.2.1,?_,?_⟩
  · intro j
    exact (ready j).2.2.2.1.trans (Nat.add_le_add (deg j)
      (Nat.add_le_add (deg j) (Nat.mul_le_mul_right k (common j).1)))
  · intro j ψ
    rw [← entry77JetRename_mass (source j) ψ (b₀:F)]
    exact (common j).2.2.2 ψ
  · intro T' ht' nt' j
    exact (get T' ht' nt' (source j) J₀ W L P A₀ C₁ hW hw hL hl ha hc (hq j) b₀ (hb j)).2.2.2.2.2.2
#print axioms entry77FullFamily
end Q484.Katz
