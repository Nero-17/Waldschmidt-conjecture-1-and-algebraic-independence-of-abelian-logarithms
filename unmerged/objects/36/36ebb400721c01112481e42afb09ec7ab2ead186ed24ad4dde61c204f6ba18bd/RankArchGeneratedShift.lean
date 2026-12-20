import Q484.HeightFull.RankArchGeneratedPlane
import Q484.HeightFull.RankArchGeneratedSample
import Q484.HeightFull.RankArchTowerAxisRead
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Crystal Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.HeightDisk PowerSeries
open Q484.Main Q484.HeightComplex Q484.CrystalFull
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
variable {K F L G : Type} [Field K] [NumberField K] [Algebra K ℂ] [NormedField F] [NumberField F]
  [Algebra K F]  [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G] {A₀ : AbelianVariety K}
local notation "B" => A₀.pointsOver F

open Q484.Upper Q484.FourierCut
variable {I : Type} [LinearOrder I] {N d : ℕ} [NeZero N]
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)
theorem rankArchGeneratedShift (E : VectorExtension A₀)
    (e₀ : A₀.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e₀]
    (s₀ : ∀ i, standardObject A₀ e₀ i ⟶ E.total)
    (c g₂ g₃ : K) (model : MarkedArchClassical E e₀ s₀ c g₂)
    (φ : B ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e₀ ⁻¹ᵁ U K 2, pivotRatios e₀ 2 z hy = ![x,y,1])
    (τ : F →ₐ[K] ℂ) (k : Fin E.degree) (deg : E.degree = 1) (hc : c ≠ 0)
    (hs₀ : ∀ i, s₀ i ≫ E.projection = standardMap A₀ e₀ i)
    (lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ)
    (law : ∀ a, model.projC (lg a) = restrictPoints A₀.variety (changeArrow τ) (φ.symm a))
    (D : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F)
    (b : I → B) {T : J → Type} [∀ j, AddCommGroup (T j)]
    (p : ∀ j, T j →+ B) (κ : ∀ j, (p j).ker ≃+ Additive Fˣ)
    (S : ∀ j, B → T j) (hs : ∀ j x, p j (S j x) = x)
    (hμ : ∀ j u v, κ j ⟨S j u + S j v - S j (u+v), by
      change p j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ u) (φ v) (φ (b j.val.2)))
    (Q : G) (π : I → G →+ B) (fT : ∀ j, G →+ T j) (pf : ∀ j x, p j (fT j x) = π j.val.1 x)
    (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (hbetti : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val)
    (R : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G))
    (h : I → ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ E.ambientPoints F)
    (proj : ∀ i r, E.project _ (h i r) = π i r.val)
    (hQ : N • Q = R.val) (free : ∀ i (m : ℤ), m • π i R.val = 0 → m = 0)
    (killV : ∀ i x, N • x = 0 → π i x.val = 0 → h i x = 0)
    (he₀ : e₀ ≫ projection (Fin 3) K = A₀.variety.hom) (l₁ l₂ : K)
    (image : Set.range e₀ = ↑(vectorCubicSet l₁ l₂))
    (realize : ∀ a b c, τ ((D.μ a b c).toMul : F) = sigmaMultiply model.S (lg a) (lg b) (lg c))
    (σ : F →+* L) (mark : ∀ i, φ (b i) ≠ 0)
    (Λ : PeriodPair) (ex : model.X = Λ.weierstrassP) (ey : model.Y = Λ.derivWeierstrassP)
    (zero : ∀ w ∈ Λ.lattice, model.S w = 0)
    (dz : ∀ w, model.S w ≠ 0 → HasDerivAt model.ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (M₀ : WeierstrassCurve F) [M₀.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic] [(M₀.map σ).IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖(M₀.map σ).a₁‖ ≤ 1) (h2 : ‖(M₀.map σ).a₂‖ ≤ 1) (h3 : ‖(M₀.map σ).a₃‖ ≤ 1)
    (h4 : ‖(M₀.map σ).a₄‖ ≤ 1) (h6 : ‖(M₀.map σ).a₆‖ ≤ 1)
    (hw : LongWEquation (M₀.map σ) W)
    (hflow : derivative (PowerSeries.X*Z) = PowerSeries.subst (PowerSeries.X*Z) (longField (M₀.map σ) W))
    (hg₂ : σ (algebraMap K F g₂) = (M₀.map σ).c₄/12) (hg₃ : σ (algebraMap K F g₃) = (M₀.map σ).c₆/216)
    (z t : I → L)
    (hz : ∀ i, ‖z i‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ∀ i, ‖t i‖ ≤ ((prime:ℝ)^6)⁻¹)
    (nz : ∀ i, z i ≠ 0)
    (hR : ∀ i, φ (π i R.val) ≠ 0) (hRb : ∀ j : J, φ (π j.val.1 R.val) + φ (b j.val.2) ≠ 0)
    (H : AddSubgroup (M₀.map σ).toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint (M₀.map σ) W Z q.val)
    (r4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M₀.c₄/48)
    (r6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M₀.c₆/864)
    (s4 : σ ((markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄/48)
    (s6 : σ ((markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆/864)
    (ez : ∀ i, rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6 (φ (π i R.val)) = (e ⟨z i,hz i⟩).val)
    (eq : ∀ i, rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6 (φ (b i)) = (e ⟨z i,hz i⟩).val)
    (value : ∀ i, σ (rankArchTorusSectionBeta E e₀ s₀ c k (h i R)) = t i - longL (M₀.map σ) W Z (z i))
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (C₀ : WeierstrassCurve.Affine ℂ) (u₀ : ℂ →+ C₀.Point)
    (aff : ∀ w, model.S w ≠ 0 → ∃ he, u₀ w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (size : Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2)
    (perm : Fin d ≃ Col I J) (coord : B → Fin 3 → F)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (axis : ∀ (a : Cent) j, fT j (basis.symm (0,a)).val = ((κ j).symm (root (a j)).val).val)
    (n : ℕ) (gamma : J → L) (hg : ∀ j, ‖gamma j‖ < (prime:ℝ)^(-(1:ℝ)/((prime:ℝ)-1)))
    (hN : 4 < N * N) :
    let P := rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6
    let H₁ := H.comap (P.comp φ.toAddMonoidHom)
    let scale := fun i => -2*markedX (φ (b i))/markedY (φ (b i))
    let ρ := fun j : J => fun x : G => scale j.val.2 * (markedCoordinate (p j) (κ j) (S j) (hs j) (fT j x) : F)
    let M := longX W⁻¹ Z (M₀.map σ).b₂
    let V := fun j : J => fun i : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) =>
      hValue (initialH M (σ (markedX (φ (π j.val.1 i.val)))) (σ (markedY (φ (π j.val.1 i.val))))
        (σ (rankArchTorusSectionBeta E e₀ s₀ c k (h j.val.1 i))) (σ (algebraMap K F g₂))) (z j.val.2)
    ∀ (base : ∀ j : J,
      let x := z j.val.1
      let q := z j.val.2
      σ (ρ j R.val) / (σ (scale j.val.2) * ((x+q)*hValue (sigmaSeries M) (x+q)) /
        (x*hValue (sigmaSeries M) x*(q*hValue (sigmaSeries M) q))*NormedSpace.exp (-t j.val.1*q)) =
        NormedSpace.exp (gamma j)),
    ∃ (r : Row) (c : Cent) (f : Row → Cent),
    let shift := rankArchShift perm r c (fun _ a _ => f a)
    (∀ (y : Y) (i : I), rankArchTorusRow (π i) H₁ (orbitMarkedPoint (n • Q) basis (y.toAdd ∘ perm.symm)) =
      QuotientAddGroup.mk' H₁ (chosenGeneratorBase coords ((shift y).toAdd ∘ perm.symm) (.inl i))) ∧
    ∀ (y : Y) (j : J),
    let x := chosenGeneratorPoint perm coords coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint (n • Q) basis (y.toAdd ∘ perm.symm)
    rankArchTorusRow (π j.val.1) H₁ g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j ⟨g,rankArchOrbitMem n Q basis _⟩ = σ (ρ j g) := by
  intro P H₁ scale ρ M V base
  let U₀ := AddSubgroup.zmultiples Q ⊔ killedBy N G
  have inj := (rankArchDiskLong_spec ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ)
    (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6).1
  have small (i : I) : π i R.val ∈ H₁ := by
    change P (φ (π i R.val)) ∈ H
    rw [ez i]
    exact (e ⟨z i,hz i⟩).property
  let W₁ := fun j : J => fun v : E.ambientPoints F =>
      hValue (initialH M (σ (markedX (φ (E.project _ v)))) (σ (markedY (φ (E.project _ v))))
        (σ (rankArchTorusSectionBeta E e₀ s₀ c k v)) (σ (algebraMap K F g₂))) (z j.val.2)
  have hv : (fun j : J => fun x : U₀ => W₁ j (h j.val.1 x)) = V := by
    funext j x
    simp only [W₁,V,proj]
  have run := rankArchGeneratedSample perm coords coord σ root prime cop n gamma hg R.val Q hQ
    basis (P.comp φ.toAddMonoidHom) (inj.comp φ.injective) H e size π hbetti hN small ρ W₁ h killV R rfl
  dsimp only at run
  rw [hv] at run
  apply run
  · intro a kill good j
    exact rankArchGeneratedPlane E e₀ s₀ c g₂ g₃ model φ compat τ k deg hc hs₀ lg law D (b j.val.2)
      (p j) (κ j) (S j) (hs j) (hμ j) U₀ Q rfl π j.val.1 (fT j) (pf j) coords basis hbetti
      R (h j.val.1) (proj j.val.1) hQ (free j.val.1) (killV j.val.1) he₀ l₁ l₂ image realize σ
      (mark j.val.2) Λ ex ey zero dz hf₂ hf₃ prime M₀ W Z h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ a kill
      (hz j.val.1) (ht j.val.1) (hz j.val.2) (nz j.val.1) (nz j.val.2) (hR j.val.1) (hRb j)
      H e he r4 r6 s4 s6 (ez j.val.1) (eq j.val.2) (value j.val.1) pos cop b₀ law₀ C₀ u₀ aff
      d1 d2 d3 size (NormedSpace.exp (gamma j)) (good j.val.1).1 (good j.val.1).2 (base j)
  · intro a j x _
    exact rankArchTowerAxisScale (p j) (κ j) (S j) (hs j) (fT j) (scale j.val.2)
      x (basis.symm (0,a)).val (root (a j)).val (axis a j)
#print axioms rankArchGeneratedShift
end Q484.HeightFull
