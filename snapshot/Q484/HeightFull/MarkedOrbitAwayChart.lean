import Q484.HeightFull.MarkedOrbitReceiveChart
import Q484.HeightFull.MarkedOrbitVectorFinite
import Q484.HeightFull.MarkedOrbitTorAway
import Q484.HeightFull.MarkedAwayScale
import Q484.HeightFull.MarkedOrbitFiniteBackend
import Q484.HeightFull.OrbitShortAway
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
variable {K : I → Type} [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
variable [∀ i, Fintype (K i)]
open Q484.HeightGrid
variable [Algebra L ℂ] {C : Type} [AddCommGroup C]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
include he hs in
theorem markedOrbitAwayChart (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (extn : SigmaExtension (markedShort g₂ g₃).Point L)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀) (sur : Function.Surjective φ₀)
    (P : ∀ i, K i → A.points) (hn : ∀ i j, (2 : ℕ) • P i j ≠ 0)
    (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (hr : ∀ i j, markedY (φ₀ (P i j)) ≠ 0)
    (G : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
    (T : ∀ i, K i → Over (Spec (.of L))) [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (toBase : ∀ i j, T i j ⟶ A.variety) [∀ i j, IsMonHom (toBase i j)]
    (liftT : ∀ i j, G ⟶ T i j) [∀ i j, IsMonHom (liftT i j)]
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    (Rstar : schemePoints G (fieldSource L)) (hR : ∀ i, markedGroundMap (liftV i) Rstar = R i)
    (inc : ∀ i j, schemeTorus L Unit ⟶ T i j)
    (κ₀ : ∀ i j, (markedGroundMap (toBase i j)).ker ≃+ Additive Lˣ)
    (hi₀ : ∀ i j a, ((κ₀ i j).symm a).val.toMul = unitSections L Unit (fun _ => a) ≫ inc i j)
    (s₀ : ∀ i j, A.points → schemePoints (T i j) (fieldSource L))
    (hs₀ : ∀ i j a, markedGroundMap (toBase i j) (s₀ i j a) = a)
    {S aux X Y ζ : ℂ → ℂ} (disc : SlopeDisc S aux X Y ζ ⊤)
    (emb : (markedShort g₂ g₃).Point →+ C) (proj : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : (markedShort g₂ g₃).Point → ℂ) (law : ∀ a, proj (log a) = emb a)
    (realize : ∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2) :
    ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ a : ℕ,
    ∀ᶠ n in atTop, ∀ w : ℕ, 3 ≤ w →
    let N := m n ^ a

    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ],
      let σ := algebraMap L F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F) (emb' : B →+ C) (log' : B → ℂ),
      (∀ z, algebraMap F ℂ (σ z) = algebraMap L ℂ z) →
      (∀ a, emb' (j a) = emb a) → (∀ a, proj (log' a) = emb' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (log' a) (log' b) (log' c)) →
      (∀ a z, proj z = emb' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj z = emb' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) →
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (liftV i))
    let pr := fun i j => mapFieldPoints (L:=F) (toBase i j)
    let lift := fun i j => mapFieldPoints (L:=F) (liftT i j)
    ∀ (d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (div : N • Q = restrictPoints G (fieldPointArrow L F) Rstar)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = σ (markedY (φ₀ a)))
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F),
    let incl := restrictPoints A.variety (fieldPointArrow L F)
    let mark := fun i j => incl (P i j)
    let φ := (markedTransport (vectorGridShort (L:=F) g₂ g₃)).toAddMonoidHom.comp aff
    ∀ (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hvec : ∀ r z Y, Good (fun i => E.project _ (p z i)) mark → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E liftV (𝟙 A.variety) e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        vec r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap L F c),
    ∀ (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (norm : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F prime place v) z‖)
    [((markedShort g₂ g₃).baseChange F).IsElliptic],
    let b := fun z i => E.project _ (p z i)
    ∀ (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
      (sec : ∀ i j, A.pointsOver F → schemePoints (T i j) (Over.mk (fieldSpecMap L F)))
      (hsec : ∀ i j a, pr i j (sec i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc i j) →
      (∀ i j b, restrictPoints (T i j) (fieldPointArrow L F) (s₀ i j b) = sec i j (incl b)) →
      (∀ i k z, pr i k (lift i k z) = b z i) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
    let tor := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    let base : Z →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    (∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z)) →
    ∀ (limit q₁ : ℕ), Fintype.card Idx + 15 * ∑ i, Fintype.card (K i) ≤ limit →
    ∀ (inside : FinitePlace F → Finset (Fin d → ZMod N)) (pure : Finset (Fin d → ZMod N))
      (recvH : ℝ), 0 ≤ recvH → recvH ≤ smoothR (m n)^2 →
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    let pts := orbitProjectiveGrid Q basis β idx 1 (Q484.Height.MarkedProjection.projection base mark coords)
    let x := fun y => ratio (pts (Multiplicative.ofAdd y))
    (∀ w ∈ receivingPlaces F place, ∀ y, (Finset.univ.filter fun a : Idx → ZMod N × ZMod N =>
      y + orbitShiftRow idx a ∈ inside w).card * q₁ ≤ Fintype.card (Idx → ZMod N × ZMod N)) →
    (∀ v y, y ∉ inside (placeIndex F place v) → y ∉ pure → ∀ i, ‖embedP v (x y i)‖ ≤ exp recvH) →
    ∃ (bad : FinitePlace F → Finset (Fin d → ZMod N))
      (loci : FinitePlace F → (Fin d → ZMod N) → Idx → Finset (ZMod N × ZMod N)),
    (∀ w ∈ receivingPlaces F place, ∀ y, (Finset.univ.filter fun a : Idx → ZMod N × ZMod N =>
      y + orbitShiftRow idx a ∈ bad w).card * q₁ ≤ Fintype.card (Idx → ZMod N × ZMod N)) ∧
    (∀ l ∉ receivingPlaces F place, ∀ y, (∑ j, (loci l y j).card) ≤ limit) ∧
    (∀ l ∉ receivingPlaces F place, ∀ y z, z (idx.symm .scalar) = 0 → (∀ j, z (idx.symm (.center j)) = 0) →
      y+z ∈ bad l → ∃ j, orbitShiftPair idx j (y+z) ∈ loci l y j) ∧
    (∀ v y, y ∉ bad (placeIndex F place v) → y ∉ pure → ∀ i, ‖embedP v (x y i)‖ ≤ exp recvH) ∧
    ∃ (cost : ℝ) (g : FinitePlace F → ℝ), 0 ≤ cost ∧ cost ≤ smoothR (m n)^w ∧
      (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s g (fun _ => 0) ≤ cost) ∧
      ∀ v y, y ∉ bad v → y ∉ pure → ∀ i, v (x y i) ≤ exp (g v) := by
  intro m deg hscale a
  let q := fun i j => φ₀ (P i j)
  have hq : ∀ i j, q i j ≠ 0 := by
    intro i j eq
    have hzero : P i j = 0 := inj₀ (eq.trans (map_zero φ₀).symm)
    exact hn i j (by rw [hzero,smul_zero])
  let u := fun i j => markedX (φ₀ (marks P i j))
  let t := fun i j => markedY (φ₀ (marks P i j))
  obtain ⟨M₀,P₀,hM₀,hP₀,comb⟩ := markedOrbitFiniteBackend g₂ g₃ u t
  obtain ⟨B₀,hB₀,vector⟩ := markedOrbitVectorFinite (K:=K) E e he s hs k R c A₀ hmodel g₂ g₃
  obtain ⟨D₀,hD₀,units⟩ := markedOrbitTorAway extn q originPt hA hq hr A.points φ₀
    (fun i j => schemePoints (T i j) (fieldSource L)) (fun i j => markedGroundMap (toBase i j))
    κ₀ s₀ hs₀ (fun i j => markedGroundMap (liftT i j) Rstar)
    disc emb proj periods exactness log law realize simple ode
  obtain ⟨M,hM,short⟩ := orbitShortAway g₂ g₃
  filter_upwards [markedAwayScale hscale a M M₀ hM hM₀ hB₀ hP₀ hD₀] with n scale
  intro w hw N F _ _ _ _ σ j B D emb' log' comp comm law' realize' nz hp hy' Z p pr lift
    d _ idx Q basis β div aff inj hx hy vec incl mark φ compat hvec place _ _ embedP norm elliptic b κ sec hsec hi same hl hμ tor base row limit q₁ card inside pure recvH hrecv hsmall coords pts x hbrecv hrx
  have hR' : ∀ i, p (N • Q) i = restrictPoints E.total (fieldPointArrow L F) (R i) := by
    intro i
    rw [div,← hR i]
    exact (markedOrbitNatural F (liftV i) Rstar).symm
  obtain ⟨bv,hbv,cbv,vecBound⟩ := vector F N d idx Z Q basis β p hR' aff inj mark vec compat
    (markedChartVector E e s liftV k c mark idx Q basis β vec hvec) M hM
  have injφ : Function.Injective φ := (markedTransport (vectorGridShort (L:=F) g₂ g₃)).injective.comp inj
  have ec : ∀ a, φ (incl a) = j (φ₀ a) := by
    apply markedOrbitMapNatural φ₀ φ inj₀ injφ
    · intro a
      exact (markedTransport_x _ _).trans (hx a)
    · intro a
      exact (markedTransport_y _ _).trans (hy a)
  obtain ⟨dv,hdv,cdv,unitBound⟩ := units F D emb' log' comp comm law' realize' nz hp hy'
  have cover : ∀ a, j a ∈ Set.range φ := by
    intro a
    obtain ⟨x,rfl⟩ := sur a
    exact ⟨incl x,ec x⟩
  have tx : ∀ i j, restrictPoints (T i j) (fieldPointArrow L F) (markedGroundMap (liftT i j) Rstar) = lift i j (N • Q) := by
    intro i j
    rw [div]
    exact markedOrbitNatural F (liftT i j) Rstar
  have tk : ∀ i j a, restrictPoints (T i j) (fieldPointArrow L F) ((κ₀ i j).symm (Additive.ofMul a)).val =
        ((κ i j).symm (Additive.ofMul (Units.map σ.toMonoidHom a))).val := by
    intro i k a
    apply Additive.toMul.injective
    change fieldPointArrow L F ≫ ((κ₀ i k).symm (Additive.ofMul a)).val.toMul = _
    rw [hi₀,← Category.assoc,MarkedProjectionData.hpUnitBaseChange,hi]
    rfl
  obtain ⟨win,torBound⟩ := unitBound N d idx Z Q basis (A.pointsOver F) β b aff mark φ injφ
    (fun i j => schemePoints (T i j) (Over.mk (fieldSpecMap L F))) pr κ sec hsec lift hl hμ
    (fun i j => ec (P i j)) incl (fun i j => restrictPoints (T i j) (fieldPointArrow L F)) ec tx
    (fun i j => markedOrbitNatural F (toBase i j)) tk (fun i j => same i j _) cover
    (fun a => markedTransport_x _ (aff a))
  have hn' : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0 := by
    rintro (i|i) j hbad
    · apply hn i j
      apply fieldPoints_injective L F A.variety
      rw [map_nsmul,map_zero]
      apply inj
      rw [map_nsmul,map_zero]
      exact hbad
    · exact Empty.elim j
  have hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j) := by
    rintro (i|i) j
    · exact hx (P i j)
    · exact Empty.elim j
  have ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j) := by
    rintro (i|i) j
    · exact hy (P i j)
    · exact Empty.elim j
  haveI : (markedShort (σ g₂) (σ g₃)).IsElliptic := by
    change (markedShort (algebraMap L F g₂) (algebraMap L F g₃)).IsElliptic
    rw [← vectorGridShort (L:=F) g₂ g₃]
    exact elliptic
  have away := short F (A.pointsOver F) φ injφ idx Q basis β base row mark win
    (receivingPlaces F place) inside limit card
  have xc : (fun a => markedX (φ a)) = (fun a => markedX (aff a)) :=
    funext fun a => markedTransport_x _ (aff a)
  simp only [show ∀ a, markedX (φ a) = markedX (aff a) from congrFun xc] at away
  obtain ⟨bad,loci,rte,loc,off,rx,g,hg,cg,all⟩ := comb F idx Q basis β base mark aff vec tor
    hn' hu ht inj win M hM bv dv (B₀*(1+Real.log (M*N:ℕ))) D₀ hbv cbv hdv cdv
    prime place embedP norm inside pure q₁ limit recvH hrecv hbrecv away hrx
    (fun v y => vecBound v (Multiplicative.ofAdd y)) (fun v y => torBound v M hM y)
  exact ⟨bad,loci,rte,loc,off,rx,_,g,(scale w hw recvH hrecv hsmall).1,
    (scale w hw recvH hrecv hsmall).2,hg,cg,all⟩
#print axioms markedOrbitAwayChart
end Q484.HeightFull
