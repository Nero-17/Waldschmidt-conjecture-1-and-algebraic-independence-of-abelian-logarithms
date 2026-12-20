import Q484.SingleCrystal.CurveActualSigned
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (Wint : WeierstrassCurve.Affine ℤ) (W₀ : WeierstrassCurve.Affine K) [(Wint.baseChange K).IsElliptic]

variable
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation (Wint.baseChange K) L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (WeierstrassCurve.baseChange (Wint.baseChange K) L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 2400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance curveSignedKummerPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Signed Module
local notation "Pts" => BernardiRationalPoints
private theorem integerProjectionRows (I A : Type) [DecidableEq I] [AddCommGroup A] :
    ∃ maps : AddSubgroup ((I → A) →+ A), (∀ i, detectorProjection i ∈ maps) ∧
      ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : A, f (Pi.single i z) = n • z := by
  let maps : AddSubgroup ((I → A) →+ A) :=
    { carrier := { f | ∀ i : I, ∃ n : ℤ, ∀ z : A, f (Pi.single i z) = n • z }
      zero_mem' := fun _ => ⟨0, fun z => by simp⟩
      add_mem' := by
        intro f g hf hg i
        obtain ⟨n, hn⟩ := hf i
        obtain ⟨m, hm⟩ := hg i
        exact ⟨n + m, fun z => by rw [AddMonoidHom.add_apply, hn, hm, add_smul]⟩
      neg_mem' := by
        intro f hf i
        obtain ⟨n, hn⟩ := hf i
        exact ⟨-n, fun z => by rw [AddMonoidHom.neg_apply, hn, neg_smul]⟩ }
  refine ⟨maps, ?_, fun _ hf => hf⟩
  intro i j
  refine ⟨if i = j then 1 else 0, fun z => ?_⟩
  change (Pi.single j z : I → A) i = _
  by_cases he : i = j <;> simp [Pi.single_apply, he]

theorem curveKummerRowFull {W : WeierstrassCurve.Affine K} (P : I → W.Point)
    (hind : LinearIndependent ℤ P)
    (H : AddSubgroup (I → Point (W.baseChange L)))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (detector : H ≠ ⊤ → ∃ c : I → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0) :
    H = ⊤ := by
  by_contra hH
  obtain ⟨c,hc,kill⟩ := detector hH
  obtain ⟨m,hm,hx⟩ := multiple
  have inj : Function.Injective (weierstrassBasePoint W L) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro y hy
    cases y with
    | zero => rfl
    | some x y hxy => cases hy
  have hsum : (∑ i, (c i * (m : ℤ)) • P i) = 0 := by
    apply inj
    simpa only [map_sum, map_zsmul, map_nsmul, map_zero, mul_smul, Nat.cast_smul_eq_nsmul ℤ,
      Pi.smul_apply] using kill _ hx
  apply hc
  funext i
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hind
    (fun j => c j * (m : ℤ)) hsum i)).resolve_right (Int.natCast_ne_zero.mpr hm.ne')

theorem SignedMarking.of_curve_kummer (n : ℤ) (hn : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → (Wint.baseChange K).Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (vScheme : G ⟶ (∏ᶜ S))
    (sq : IsPullback u vScheme (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (vScheme ≫ Pi.π S j)]
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction (Wint.baseChange K) L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ S j), a ≫ f j = 1 → ∃ b, b ≫ i j = a)
    {J : Type} [Fintype J]
    (emb : moving.A.variety.left ⟶ space J K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection J K = moving.A.variety.hom)
    (sections : ∀ j (a : moving.A.variety.left), ∃ V : moving.A.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource B V ⟶ S j, s ≫ f j = openArrow B V)
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => b₁ (mapFieldPoints (u ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint (Wint.baseChange K) L (P j))
    (e : ∀ l : Nat.Primes, killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ l v, e l v v = 0)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val El),
      x.val = (periodTower (Wint.baseChange K) L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower (Wint.baseChange K) L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((e l x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ l : Nat.Primes, ∀ (g : (weierstrassKernel (Wint.baseChange K) L l.val)) v w, torsionTranslate l.val g (e l v w) =
      e l (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, CurveRigidGeometry l.val (weierstrassBasePoint (Wint.baseChange K) L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base (Wint.baseChange K) L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K comult) (i j)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (e l))

    (pairings : ∀ (p : Nat.Primes) (n : ℕ), PerfectWeil (Wint.baseChange K) L (p.val^n) ∧ PerfectWeil W₀ L (p.val^n))
    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate d₀ (moving.betti.weilDetOfPerfect d₀ pairings)).range.FiniteIndex)
    (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    (eW : BernardiRationalPoints Wint ≃+ Wq.Point)
    (idx : I ≃ Fin (Module.finrank ℚ (ℚ ⊗[ℤ] Wq.Point)))
    (mult : ℕ) (hmult : 0 < mult)
    (hP : P = fun i => Q484.Signed.toK Wint K (mult • Q484.Signed.windowBernardiLift Wq eW (idx i)))
    (bertrand : ∃ H : AddSubgroup (I → El),
      (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint (Wint.baseChange K) L (P i)) ∈ H) ∧
      (H ≠ ⊤ → ∃ c : I → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0) ∧
      (letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap (Wint.baseChange K) L P (moving.tower P) (moving.start P) (moving.step P)).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}))
    [IsAlgClosure K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)

    {T₀ : Type} [Field T₀] [CharZero T₀]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (mp : MarkIndex I (PairIndex I) → T₀) (Bcr : Matrix (Fin 2) (Fin 2) T₀)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (mark : MarkIndex I (PairIndex I) → ℂ)

    {F₀ : Type} [Field F₀] [CharZero F₀] [Algebra F₀ T₀] [Algebra.IsAlgebraic ℚ F₀] [IsScalarTower ℚ F₀ T₀]
    {N : Type} [AddCommGroup N] [Module T₀ N]
    {s : Basis (Fin 2) T₀ N} {v : N →ₗ[T₀] N}
    {Q : (ℚ ⊗[ℤ] Wq.Point) →ₗ[ℚ] T₀} {T : (ℚ ⊗[ℤ] Wq.Point) →ₗ[ℚ] (ℚ ⊗[ℤ] Wq.Point) →ₗ[ℚ] T₀}
    {M : Type} [AddCommGroup M] [Module T₀ M]
    (r : Basis (Fin 2) T₀ M) (cmp : M ≃ₗ[T₀] N) (fcr : M →ₗ[T₀] M)
    (a : ℤ)
    (comm : ∀ x, v (cmp x) = cmp (fcr x))
    (cyclic : fcr (r 0) = r 1)
    (ιp : ℚ_[prime] →+* T₀)
    (Mf : Matrix (Fin 2) (Fin 2) ℚ_[prime])
    (hm : ∀ i j, s.repr (((prime : T₀)⁻¹ • v) (s j)) i = ιp (Mf i j))
    (ht : Mf.trace = (a : ℚ_[prime]) / prime) (hdet : Mf.det = 1 / (prime : ℚ_[prime]))
    {C : Type} [Field C] [Algebra C T₀] (d : C) (hd : d ≠ 0)
    (pair : N →ₗ[T₀] N →ₗ[T₀] T₀)
    (pω : pair (s 0) (s 0) = 0) (pη : pair (s 1) (s 1) = 0)
    (pωη : pair (s 0) (s 1) = algebraMap C T₀ d)
    (pηω : pair (s 1) (s 0) = -algebraMap C T₀ d)
    (hcup : pair (cmp (r 0)) (cmp (r 1)) = algebraMap C T₀ d)
    (t : I → T₀) (hs : ∀ x y, T x y = T y x)
    (logUnit : T₀ˣ →* Multiplicative T₀
)
    (sigma : Pts Wint → T₀
)
    (correction : Pts Wint → T₀
)
    (normalized : BernardiNormalized
    (bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun x => sigma x * correction x))
    (fun x => T ((windowBernardiIncl Wq eW) x) ((windowBernardiIncl Wq eW) x))
)
    (disc : AddSubgroup (Pts Wint)
)
    (quad : ∀ x y : disc,
    let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX
      (fun z => sigma z * correction z)
    b ↑(x+y) + b ↑(x-y) = 2*b ↑x + 2*b ↑y
)
    (small : ∀ i, mult • (fun i => windowBernardiLift Wq eW (idx i)) i ∈ disc
)
    (regular : ∀ x ∈ disc, x ≠ 0 →
    (Nat.sqrt (bernardiX x).den : T₀) ≠ 0 ∧ sigma x ≠ 0 ∧ correction x ≠ 0 ∧
    bernardiUpperLog logUnit (correction x) = (Wint.b₂ : T₀) * Q ((windowBernardiIncl Wq eW) x)^2 / 24)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)

    (hB : Bcr = LinearMap.toMatrix s r cmp.symm.toLinearMap)
    (hmp : mp = scaledMarks (n : T₀)
      (fun i j => if j = 0 then Q (mult • (actualWindowBasis Wq idx) i) else t i) (fun j : PairIndex I =>
        let x := mult • windowBernardiLift Wq eW (idx j.val.1)
        let y := mult • windowBernardiLift Wq eW (idx j.val.2)
        let den := fun z : Pts Wint => (Nat.sqrt (bernardiX z).den : T₀)
        bernardiUpperLog logUnit
          (den (x+y)*sigma x*sigma y/(den x*den y*sigma (x+y))) + t j.val.1 * Q (windowBernardiIncl Wq eW y)))
    (hu : U.det ≠ 0) (hv : V.det = 1)
    (data :
      ∀ (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
        (anchor : MarkIndex I (PairIndex I) ⊕ Fin 5 → ℕ), anchorValue p anchor ≠ 0 →
        let k := 2 * degreeBound p
        let d := (Fintype.card (Col I (PairIndex I)))^k
        let w := tensorPower k (rawFrame U V mark)
        let word : FrameWord I (PairIndex I) k := fun _ => .scalar
        let initial := symmetryForms (Col I (PairIndex I)) k
        let b := 100*d*k
        2 ≤ k → 0 < b →
        let l := prime
          ∀ (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ),
            Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
            Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, DenseSelectedAt word w initial k l b d r (j r) (q r) (pool r)) →
            (∀ᶠ r in atTop, pool r = Q484.Main.primeWindowSet (window b r (j r))) →
            Tendsto (fun r => window b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, ∀ l ∈ pool r, window b r (j r) ≤ l) →
            let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
            let m := fun r => Q484.Main.sampledIndex (F r) (pool r) (q r)
            let N := fun r => (m r)^k
            PaperScale m (fun r => degree b r (j r)) →
            (∀ᶠ r in atTop, degree b r (j r) ≤ (∏ t ∈ pool r, t) ∧
              Q484.Main.stageSize d (level b d r) (j r) ≤ m r ∧
              m r ≤ 2 * Q484.Main.stageSize d (level b d r) (j r) ∧ ¬ l ∣ m r) →
            ∀ [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime] [∀ r, NeZero (N r)],
            ∀ (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r),
            actualWindowNodes (Wint.baseChange K) W₀ reference moving G E R f u vScheme sq comult i zero ex U V mark k b word initial j q pool hdv ∧
            ∃ (D : ℕ) (cost : ℝ) (α β C D₀ : ℝ) (ef ep en nv cap : ℕ),
              0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 < D ∧ 0 < α ∧ α < 1/(b:ℝ) ∧ ∀ᶠ r in atTop,
              prevBits b r (j r) ≤ (m r)^3 →
              ∀ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹ →
              ∀ h : ∀ i, anchor i < (m r)^D,
              ∃ (c : Node I (PairIndex I) ((m r)^D) → Cross I (PairIndex I) ℂ) (c₀ z : Cross I (PairIndex I) T₀),
                WindowRawRows prime place k ef ep en nv cap β C D₀ cost
                  (upperQ α (m r) (degree b r (j r)))
              p mp Bcr U (F r) (m r) (fun i => ⟨anchor i,h i⟩) c c₀ z) :
    SignedMarking F₀ s v Q T (actualWindowBasis Wq idx) := by
  have hind : LinearIndependent ℤ P := by
    rw [hP]
    exact (Q484.Signed.windowBernardiToKIndependent Wq eW K mult hmult).comp idx idx.injective
  obtain ⟨H, multiple, detector, relative⟩ := bertrand
  have hH := curveKummerRowFull (W := Wint.baseChange K) P hind H multiple detector
  obtain ⟨maps, rowProj, nonCM⟩ := integerProjectionRows I El
  exact SignedMarking.of_actual_curve Wint W₀ reference moving G n hn E skew unit P R f u vScheme sq hb₀ hb₁
    comult i zero ex emb hemb sections hgA hgB hetA hetB proj e alt comparison weil D
    pairings image H Wq eW idx mult hmult hP multiple maps rowProj nonCM
    (fun h => (h hH).elim) relative ball prime place mp Bcr U V mark r cmp fcr a comm cyclic
    ιp Mf hm ht hdet d hd pair pω pη pωη pηω hcup t hs logUnit sigma correction normalized disc
    quad small regular planes hB hmp hu hv data

#print axioms curveKummerRowFull
#print axioms SignedMarking.of_curve_kummer
end Q484.JointCrystal


