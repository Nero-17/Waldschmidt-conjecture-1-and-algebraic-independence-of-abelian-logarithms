import Q484.Katz.Entry77FullGrid
import Q484.Katz.Entry77GridMaskFamily
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Height.ComplexFactor MvPolynomial
namespace Q484.Katz
open Q484.JointCrystal Q484.Height IsLocalRing WeierstrassCurve
open scoped Classical
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def Entry77FullPlaces {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F) (p : ℝ)
    (ℓ : ℕ) : Prop :=
    let φ := algebraMap F K
    let i := (traceTransportBall K).subtype
    let c := fun _ : Fin 2 => ()
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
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
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ¬ ℓ ∣ n →
    ∃ (v₀ : killedBy n U.toAffine.Point ≃+ killedBy n Z.toAffine.Point)
      (v₁ : killedBy n V.toAffine.Point ≃+ killedBy n Z.toAffine.Point)
      (B₀ B₁ : Z.toAffine.Point → K),
    JetModelSlopeLaw Z U v₀ B₀ ∧ JetModelSlopeLaw Z V v₁ B₁ ∧
    (∀ t : Z.toAffine.Point, n • t = 0 → t ≠ 0 → ∀ j : Fin 3,
      ‖jetSectionTriple U (jetLabelPoint v₀ t) (B₀ t) (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖) ∧
    Nat.card (killedBy n Z.toAffine.Point) = n^2 ∧
    ∀ (I : Type) (source : I → MvPolynomial Entry77Vars F) (J₀ Dmax b₀ : ℕ)
      (W L P A₀ R₀ : ℝ),
    0 < b₀ → (∀ (ψ : F →+* ℂ) j, simplexMass (MvPolynomial.map ψ (source j)) ≤ R₀) →
    0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ A₀ → (∀ j m, m ∈ (source j).support → ‖φ ((source j).coeff m)‖ ≤ (2:ℝ)^A₀) →
    (∀ j, (source j).totalDegree ≤ Dmax) →
    (∀ j, MvPolynomial.C (b₀ : F) * source j ∈ jetIntegral _ (integralClosure ℤ F).toSubring) →
    let H := fun D : ℕ =>
      ⌈(W*(E*(D+(J₀+1)+1) : ℕ) + 40*(P+(A₀+C₁*((J₀:ℝ)+D))/40))/L⌉₊
    let den := fun D : ℕ => r₀^(D+H D*k)*((H D).factorial*d₀^(H D))
    let cost := fun D : ℕ => (H D:ℝ)*Real.log ((H D:ℝ)+2)+C₀*((D:ℝ)+H D)
    ∃ poly : I → MvPolynomial Entry77Vars F,
      (∀ j, (poly j).totalDegree ≤ Dmax+(Dmax+H Dmax*k)) ∧
      (∀ j, MvPolynomial.C ((b₀*den Dmax:ℕ) : F) * poly j ∈ jetIntegral _ (integralClosure ℤ F).toSubring) ∧
      (∀ (ψ : F →+* ℂ) j, simplexMass (MvPolynomial.map ψ (poly j)) ≤ R₀ * Real.exp (2*cost Dmax)) ∧
    ∀ (M : Type) [Field M] [CharZero M] [Algebra F M] (S : Type) (σ : S → M →+* K)
    (compat : ∀ s, (σ s).comp (algebraMap F M) = φ)
    (v w : Multiplicative (Fin (d+1) → ZMod n) → Values (F:=M) Entry77Labels)
    (ok : Multiplicative (Fin (d+1) → ZMod n) → Prop)
    (valid : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n → ok x) (Y : ∀ i, Entry77Labels i → F)
    (D : Q484.CrystalFull.Frame ℂ) (D₁ D₀ : Unit → Q484.CrystalFull.Frame ℂ)
    (τ : M →+* ℂ) (chart₁ chart₀ : Entry77Axes → EllipticChart Entry77Labels)
    (he : ∀ j, chart₁ (none,j) = chart₀ (none,j))
    (m₀ : ∀ s, ∃ e₀, Entry77GridModel index (σ s) U v₀ B₀ D D₀ τ chart₀ e₀)
    (m₁ : ∀ s, ∃ e₁, Entry77GridModel index (σ s) V v₁ B₁ D D₁ τ chart₁ e₁)
    (grid₁ : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n →
      GridManyValues τ (v x) (periodForms (manyPairIndex index) (manyPairPeriod index D D₁)
        (fun _ => false)) chart₁ (entry77GridArg x))
    (grid₀ : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n →
      GridManyValues τ (w x) (periodForms (manyPairIndex index) (manyPairPeriod index D D₀)
        (fun _ => false)) chart₀ (entry77GridArg x))
    (fixed : ∀ s, (∃ basis : (Fin 2 → ZMod n) ≃+ killedBy n U.toAffine.Point,
        ∀ (x : Multiplicative (Fin (d+1) → ZMod n)) (w : Values (F:=M) Entry77Labels),
        GridManyValues τ w (periodForms (manyPairIndex index) (manyPairPeriod index D D₁)
          (fun _ => false)) chart₁ (entry77GridArg x) →
        let P := fun i => basis (entry77GridColumn index x.toAdd (none,i))
        (∀ i, (P i).val ≠ 0) ∧
        (∀ i, σ s (w.W (none,i)) = affineCoords U.toAffine (P i).val false + U.b₂/12) ∧
        (∀ i, σ s (w.W' (none,i)) = 2*affineCoords U.toAffine (P i).val true +
          U.a₁*affineCoords U.toAffine (P i).val false + U.a₃) ∧
        (∀ i, σ s (w.B (none,i)) = B₀ (v₀ (P i)).val)))
    (R : ℝ) (c' : ℕ), 2 ≤ R → 4 ≤ n → R^62 ≤ (n:ℝ) → (c':ℝ) ≤ R →
    ∃ shift : S → Equiv.Perm (Multiplicative (Fin (d+1) → ZMod n)),
    ∃ small : S → I → Finset (Multiplicative (Fin (d+1) → ZMod n)),
      (∀ s u, ((small s u).card : ℝ)*R^62 +
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod n)) : ℝ)*c' ≤
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod n)) : ℝ)*R^31) ∧
      ∀ s u x, x ∉ small s u → ∀ k, (∑ t, k t) ≤ J₀ →
    ‖σ s (jetAtPoint (denom Entry77Labels) (fun i => frameManyW (entry77GridG₂ fixedCols E₁) Y (a i)) source (point (ok x) (v x)) u k) -
      eval₂Hom (σ s) (fun ij => Bp ij.1 ij.2)
        (entry77JetTargetPoly (w (shift s x)) (entry77GridG₂ fixedCols E₀) a (MvPolynomial.map (algebraMap F M) (poly u)) k)‖ ≤ (2:ℝ)^(-40*P)

theorem entry77FullPlaces {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F) (p : ℝ)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [hlp : Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (good : ‖algebraMap F K E₀.Δ‖ = 1) (hp : 1 < p)
    (ξ₀ : Fin 2 → Fin (d+1) → Fin 2 → K)
    (hξ : ∀ i j, ξ₀ i j = ![algebraMap F K ((a j).z (some (),i)),algebraMap F K ((a j).t (some (),i))])
    (frames : Entry77Frames (σ:=Fin (d+1)) ‖ξ₀‖ E₀ (fun _ : Unit => E₁) (fun _ => Bp)) :
    Entry77FullPlaces E₀ E₁ Bp index fixedCols a p ℓ := by
  have tail := entry77FullGrid E₀ E₁ Bp index fixedCols a p lattice uniform ℓ hπ good hp ξ₀ hξ frames
  unfold Entry77FullPlaces
  intro φ i c
  unfold Entry77FullGrid at tail
  obtain ⟨C₁,hC₁,u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,run⟩ := tail
  refine ⟨C₁,hC₁,u,hu,ρ,hr,hr',path,?_⟩
  intro W₀ A B
  refine ⟨h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,?_⟩
  intro J U V J' Z n _ hn prime
  obtain ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,card,get⟩ := run n hn prime
  refine ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,card,?_⟩
  intro I source J₀ Dmax b₀ W L P A₀ R₀ hb₀ hR hW hw hL hl ha hq hdeg hb H den cost
  obtain ⟨poly,deg,intg,mass,readout⟩ :=
    get I source J₀ Dmax b₀ W L P A₀ R₀ hb₀ hR hW hw hL hl ha hq hdeg hb
  refine ⟨poly,deg,intg,mass,?_⟩
  intro M _ _ _ S σ compat v w ok valid Y D D₁ D₀ τ chart₁ chart₀ he m₀ m₁ grid₁ grid₀ fixed
    R c' hR' hn' hs hc
  exact entry77GridMaskFamily index n hR' hn' hs hc J₀ P
    (fun (s : S) (u : I) x y k =>
    ‖σ s (jetAtPoint (denom Entry77Labels) (fun i => frameManyW (entry77GridG₂ fixedCols E₁) Y (a i)) source (point (ok x) (v x)) u k) -
      eval₂Hom (σ s) (fun ij => Bp ij.1 ij.2)
        (entry77JetTargetPoly (w y) (entry77GridG₂ fixedCols E₀) a (MvPolynomial.map (algebraMap F M) (poly u)) k)‖)
    (fun s => readout M (σ s) (compat s) v w ok valid Y D D₁ D₀ τ chart₁ chart₀
      he (m₀ s) (m₁ s) grid₁ grid₀ (fixed s))
#print axioms entry77FullPlaces
end Q484.Katz
