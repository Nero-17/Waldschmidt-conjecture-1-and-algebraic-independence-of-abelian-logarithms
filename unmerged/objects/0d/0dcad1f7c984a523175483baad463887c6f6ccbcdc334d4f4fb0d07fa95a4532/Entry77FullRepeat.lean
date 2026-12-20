import Q484.Katz.Entry77FullTower
import Q484.Katz.Entry77GridRepeatPrice
open Q484.General Q484.Upper Q484.Stopping
open Q484.Signed.Direct Q484.HeightGrid Q484.Local
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Height.ComplexFactor MvPolynomial
namespace Q484.Katz
open Q484.JointCrystal Q484.Height IsLocalRing WeierstrassCurve
open scoped Classical
open Q484.Crystal Q484.CrystalFull Q484.Smooth MvPowerSeries Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

attribute [local instance] primeFact weierstrassAction
def Entry77FullRepeat {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F) (p : ℝ)
    (ℓ : ℕ) : Prop :=
    let φ := algebraMap F K
    let i := (traceTransportBall K).subtype
    let c := fun _ : Fin 2 => ()
    ∃ (A' G : ℝ) (s g : ℕ), 0 ≤ A' ∧ 0 ≤ G ∧ 0 < s ∧ 0 < g ∧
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
    0 ≤ R₀ → 0 < b₀ → (∀ (ψ : F →+* ℂ) j, simplexMass (MvPolynomial.map ψ (source j)) ≤ R₀) →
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
    ∀ [Algebra F ℂ] (Ω : Type) [Field Ω] [Algebra F Ω] [DecidableEq Ω]
      [Algebra Ω ℂ] [IsScalarTower F Ω ℂ] [IsGalois F Ω]
      (betti : ∀ i : Option Unit, CurveBetti (markedShort ((i.elim E₀ (fun _ => E₁)).c₄/12)
        ((i.elim E₀ (fun _ => E₁)).c₆/216)) Ω)
      (M : IntermediateField F Ω) [Normal F M] [NumberField M] [DecidableEq M]
      (ρ' : (M ≃ₐ[F] M) →* CoordinateAut (Q484.CrystalFull.Letter Unit) n)
      (decode : ∀ (g : Ω ≃ₐ[F] Ω) x i t, manyNodeDecode betti n (ρ' (g.restrictNormal M) x) i t =
        torsionTranslate n g (manyNodeDecode betti n x i t))
    (S : Type) (σ : S → M →+* K)
    (compat : ∀ s, (σ s).comp (algebraMap F M) = φ)
    (v : Multiplicative (Fin (d+1) → ZMod n) → Values (F:=M) Entry77Labels)
    (ok : Multiplicative (Fin (d+1) → ZMod n) → Prop)
    (valid : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n → ok x) (Y : ∀ i, Entry77Labels i → F)
    (a₀ : Entry77GridReadout F M E₀) (a₁ : Entry77GridReadout F M E₁)
    (grid₁ : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n →
      GridManyValues (algebraMap M ℂ) (v x) (periodForms (manyPairIndex index) (manyPairPeriod index a₀.frame (fun _ => a₁.frame))
        (fun _ => false)) (entry77GridReadoutCharts a₀ a₁) (entry77GridArg x))
    (B' z : ℕ) (hB' : 1 ≤ B') (hz : 0 < z)
    (hx : ∀ (σ : M →+* ℂ) y, ‖σ (v y).X‖ ≤ (B':ℝ))
    (hw : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).W i)‖ ≤ (B':ℝ))
    (hw' : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).W' i)‖ ≤ (B':ℝ))
    (hb : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).B i)‖ ≤ (B':ℝ))
    (hxI : ∀ y, IsIntegral ℤ ((z:M)*(v y).X))
    (hwI : ∀ y i, IsIntegral ℤ ((z:M)*(v y).W i))
    (hw'I : ∀ y i, IsIntegral ℤ ((z:M)*(v y).W' i))
    (hbI : ∀ y i, IsIntegral ℤ ((z:M)*(v y).B i)),
    let w := entry77GridRepeat index v
    (    let D' := Dmax+(Dmax+H Dmax*k)
    let archT := ((((d+1:ℕ):ℝ)+1)*(1+Fintype.card Entry77Aug * ((6+G)*(2*A')) * ((D'+J₀*3:ℕ):ℝ)))^J₀ *
        (R₀ * Real.exp (2*cost Dmax)) * (B':ℝ)^(D'+J₀*3)
    let target := fun u y => entry77JetTargetPoly (w y) (entry77GridG₂ fixedCols E₀) a
        (MvPolynomial.map (algebraMap F M) (poly u))
    let b' := (b₀*den Dmax)*(s*g)^J₀*J₀.factorial*z^(D'+J₀*3)
    0 ≤ archT ∧
    (∀ u y k, (∑ i,k i) ≤ J₀ → (target u y k).totalDegree ≤ J₀) ∧
    (∀ (τ : M →+* ℂ) u y k, (∑ i,k i) ≤ J₀ → ∀ m, ‖τ ((target u y k).coeff m)‖ ≤ archT) ∧
    jointEnvelope (fun x => ∃ u y k, (∑ i,k i) ≤ J₀ ∧ ∃ m, (target u y k).coeff m = x)
      (Real.log b' + Real.log (max 1 archT))) ∧
    ∀ (R : ℝ) (c' : ℕ), 2 ≤ R → 4 ≤ n → R^62 ≤ (n:ℝ) → (c':ℝ) ≤ R →
    ∃ shift : S → Equiv.Perm (Multiplicative (Fin (d+1) → ZMod n)),
    ∃ small : S → I → Finset (Multiplicative (Fin (d+1) → ZMod n)),
      (∀ s u, ((small s u).card : ℝ)*R^62 +
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod n)) : ℝ)*c' ≤
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod n)) : ℝ)*R^31) ∧
      ∀ s u x, x ∉ small s u → ∀ k, (∑ t, k t) ≤ J₀ →
    ‖σ s (jetAtPoint (denom Entry77Labels) (fun i => frameManyW (entry77GridG₂ fixedCols E₁) Y (a i)) source (point (ok x) (v x)) u k) -
      eval₂Hom (σ s) (fun ij => Bp ij.1 ij.2)
        (entry77JetTargetPoly (w (shift s x)) (entry77GridG₂ fixedCols E₀) a (MvPolynomial.map (algebraMap F M) (poly u)) k)‖ ≤ (2:ℝ)^(-40*P)

theorem entry77FullRepeat {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) [E₀.IsElliptic] [E₁.IsElliptic] (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F) (p : ℝ)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [hlp : Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (good : ‖algebraMap F K E₀.Δ‖ = 1) (hp : 1 < p)
    (ξ₀ : Fin 2 → Fin (d+1) → Fin 2 → K)
    (hξ : ∀ i j, ξ₀ i j = ![algebraMap F K ((a j).z (some (),i)),algebraMap F K ((a j).t (some (),i))])
    (frames : Entry77Frames (σ:=Fin (d+1)) ‖ξ₀‖ E₀ (fun _ : Unit => E₁) (fun _ => Bp)) :
    Entry77FullRepeat E₀ E₁ Bp index fixedCols a p ℓ := by
  have tail := entry77FullTower E₀ E₁ Bp index fixedCols a p lattice uniform ℓ hπ good hp ξ₀ hξ frames
  unfold Entry77FullRepeat
  intro φ i c
  unfold Entry77FullTower at tail
  obtain ⟨A',G,s,g,hA',hG,hs,hg,C₁,hC₁,u,hu,ρ,hr,hr',path,h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,run⟩ := tail
  refine ⟨A',G,s,g,hA',hG,hs,hg,C₁,hC₁,u,hu,ρ,hr,hr',path,?_⟩
  intro W₀ A B
  refine ⟨h,E,d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,cs,dir,eqC,eqD,?_⟩
  intro J U V J' Z n _ hn prime
  obtain ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,card,get⟩ := run n hn prime
  refine ⟨v₀,v₁,B₀,B₁,law₀,law₁,fix,card,?_⟩
  intro I source J₀ Dmax b₀ W L P A₀ R₀ hR₀ hb₀ hR hW hw hL hl ha hq hdeg hb H den cost
  obtain ⟨poly,deg,intg,mass,budget,readout⟩ :=
    get I source J₀ Dmax b₀ W L P A₀ R₀ hR₀ hb₀ hR hW hw hL hl ha hq hdeg hb
  refine ⟨poly,deg,intg,mass,?_⟩
  intro iF Ω _ _ _ _ _ _ betti M _ _ dm ρ' decode S σ compat v ok valid Y a₀ a₁ grid₁
    B' z hB' hz hx hw'₀ hw'₁ hbx hxI hwI hw'I hbI w
  obtain ⟨hx₂,hw₂,hw₂',hb₂,hxI₂,hwI₂,hw'I₂,hbI₂⟩ :=
    entry77GridRepeatPrice index v B' z hx hw'₀ hw'₁ hbx hxI hwI hw'I hbI
  refine ⟨budget M _ w B' z hB' hz hx₂ hw₂ hw₂' hb₂ hxI₂ hwI₂ hw'I₂ hbI₂,?_⟩
  have chart : (fun i : Entry77Axes => entry77GridReadoutCharts a₀ a₁ (none,i.2)) =
      entry77GridReadoutCharts a₀ a₀ := by
    funext i
    rcases i with ⟨_ | j,k⟩ <;> rfl
  have grid₀ := entry77GridRepeat_values index a₀.frame (fun _ => a₁.frame)
    (algebraMap M ℂ) (entry77GridReadoutCharts a₀ a₁) v grid₁
  rw [chart] at grid₀
  exact readout Ω betti M ρ' decode S σ compat v w ok valid Y a₀ a₁ grid₁ grid₀
#print axioms entry77FullRepeat
end Q484.Katz
