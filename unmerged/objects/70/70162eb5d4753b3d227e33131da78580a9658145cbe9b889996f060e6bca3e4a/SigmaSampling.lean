import Q484.HeightFull.OpenImage
import Q484.HeightFull.SigmaScale
import Q484.HeightFull.LineScale

#check _root_.Q484.Height.allTorsionKernel_closed
#check _root_.Q484.Height.markedDivisionTower_open_of_index
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
#check Q484.Height.markedDivisionTower_open_of_index
#check Q484.Height.adelicKummer_open_change_tower
private def basisJ : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]
private theorem basisJ_skew : ∀ i j, basisJ i j = -basisJ j i := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [basisJ]
private theorem basisJ_unit : IsUnit basisJ.det := by norm_num [basisJ,Matrix.det_fin_two]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
noncomputable def cm_sigma_scale
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0)
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (sections : ∀ j, ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1)
    (mul : ∀ j (a b : Additive Lˣ), unitPoint K L Unit (fun _ => a+b) ≫ incl j =
      (unitPoint K L Unit (fun _ => a) ≫ incl j) * (unitPoint K L Unit (fun _ => b) ≫ incl j))
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (q₀ : Nat.Primes → ℕ → I → El)
    (start₀ : ∀ l i, l.val • q₀ l 0 i = weierstrassBasePoint W L (P i))
    (step₀ : ∀ l m i, l.val • q₀ l (m+1) i = q₀ l m i)
    (index₀ : 0 < (adelicKummerMap W L P q₀ start₀ step₀).range.index)
    (D : PointBiextension El L)
    (rigid : ∀ h z, D.trivial (D.sum 0 0 0 h z) =
      D.trivial z.val.1 + D.trivial z.val.2)
    (iso : ∀ j : PairIndex I, D.H (weierstrassBasePoint W L (P j.val.2)) ≃+ fieldRows (S j) L)
    (fi : ∀ j m, (iso j (D.j _ m)).toMul = unitPoint K L Unit (fun _ => m) ≫ incl j)
    (fp : ∀ j y, identify (mapFieldPoints (f j) (iso j y)) = D.π _ y)
    (ρ : ∀ l : Nat.Primes, D.Transport (weierstrassKernel W L l.val))
    (nat : ∀ (l : Nat.Primes) (g : weierstrassKernel W L l.val) (j : PairIndex I)
      (q : PullIndex l.val (weierstrassBasePoint W L (P j.val.2))) (y : D.H q.val),
      iso j (D.power l.val _ _ (pullIndexTranslate l.val _
        (weierstrassKernel_base W L l.val (P j.val.2)) g q).property ((ρ l).act g _ y)) =
      g • iso j (D.power l.val _ _ q.property y))
    (quasi : ℤ × ℤ →+ ℂ)
    (sigma : ℂ → ℂ) (hs : SigmaPeriods sigma Λ quasi)
    (frame : D.RationalFrame (complexPointEmbedding W L) exp sigma)
    (zeroPower : ∀ b x, D.trivial (D.power 0 b 0 (zero_smul ℕ b) x) = 0)
    (nextPower : ∀ (m : ℕ) b x,
      D.power (m+1) b ((m+1) • b) rfl x =
        D.sum (m • b) b ((m+1) • b) (succ_nsmul b m).symm
          ⟨(D.power m b _ rfl x, x), D.overBase m b _ rfl x⟩)
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) =
      2 * Real.pi * Complex.I) 
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ)
    (hw₀ : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
      markStopped r₀ d w (cutoff b t) (level b d t) (j t))
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    (X₀ : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X₀.hom]
    (g : G.left ⟶ X₀.left)
    (hg : g ≫ X₀.hom = G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (kernel : c ≫ arrow = lineBase _ ≫ 1)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j)
    (T : Finset ℕ)
    (models : ∀ l : ℕ, l.Prime → l ∉ T → ∀ N : ℕ, ¬ l ∣ N →
      ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
        [IsDiscreteValuationRing O] [HenselianLocalRing O]
        [IsAlgClosed (ResidueField O)] [CharP (ResidueField O) l]
        [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O),
        (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
        LineModel G B X₀ g (fun s => arrow ≫ Pi.π (fun _ : I => B) s) c N H base) 
    {k₁ width : ℕ} (hk : 2 ≤ k₁) (hw : 0 < width)
    {C₀ E₀ T₀ E₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (size : ℕ) (p : ℕ) (hp : p.Prime) (a : ℝ) (haPos : 0 < a)
    (ha₀ : 1 / (b : ℝ) ≤ a) :=
  let div := divisionOfPeriods W exp Λ hexp hinj exactness
  let hi := Q484.Height.adelicKummer_open_change_tower W L P q₀ start₀ step₀ index₀
    (markedDivisionTower W P div) (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)
  let hf := sigma_frames W exp Λ hexp hinj exactness B f identify P incl D rigid iso fi fp
    ρ nat quasi sigma hs frame zeroPower nextPower oriented
  cm_poincare_line_scale W exp Λ hexp hinj exactness G B
    f arrow v sq identify hb₀ R n nonzero basisJ basisJ_skew basisJ_unit P incl sections kernel₁ mul proj hi hf r₀ w hw₀ hb stop
    ground X₀ g hg c kernel hc T models hk hw hC₀ hT₀ hE₀ hE₁ size p hp a haPos ha₀

#print axioms cm_sigma_scale
end Q484.Height




