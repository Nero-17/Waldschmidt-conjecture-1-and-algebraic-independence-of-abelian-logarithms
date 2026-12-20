import Q484.SignedFull.DirectPsiTowerSample
import Q484.HeightFull.RankArchGeneratedSizeActual
import Q484.HeightFull.RankArchTowerAxisRead
import Q484.HeightFull.ChosenTowerOrientation
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e₀ : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e₀]
    (s : ∀ i, standardObject A e₀ i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e₀ s c g₂)

variable (k : Fin E.degree) (τ : F →ₐ[L] ℂ)

open Q484.Upper Q484.Crystal Q484.FourierCut
variable {I G : Type} [LinearOrder I] [AddCommGroup G] [CharZero F] {d N : ℕ} [NeZero N]
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)
local notation "B₀" => (A.pointsOver F)

open Q484.HeightDisk Q484.Height.MarkedUnit Q484.Readout
theorem directPsiRootImages (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* ℂ) :
    ∃ e : ZMod N ≃+ ZMod N, ∀ a : ZMod N,
      σ ((root a).val.toMul : F) =
        (((canonicalBettiRoot ℂ N (NeZero.ne N)).symm (e a)).val.toMul : ℂ) := by
  obtain ⟨root',hr⟩ := chosenTowerRoot root σ
  refine ⟨root.trans root'.symm,?_⟩
  intro a
  have h := chosenGeneratorRoot σ root' hr ℂ (root'.symm (root a))
  rw [root'.apply_symm_apply] at h
  exact h

#print axioms directPsiRootImages

include data τ k in
theorem directPsiTowerModelSample [NumberField F]
    (B : WeierstrassCurve.Affine ℤ)
    [(WeierstrassCurve.map B (Int.castRingHom F)).IsElliptic]
    [((markedShort (algebraMap ℚ L ((B.c₄ : ℚ)/12)) (algebraMap ℚ L ((B.c₆ : ℚ)/216))).baseChange F).IsElliptic]
    [(((markedShort (algebraMap ℚ L ((B.c₄ : ℚ)/12)) (algebraMap ℚ L ((B.c₆ : ℚ)/216))).baseChange L).baseChange ℂ).IsElliptic]
    (φ : B₀ ≃+ ((markedShort (algebraMap ℚ L ((B.c₄ : ℚ)/12)) (algebraMap ℚ L ((B.c₆ : ℚ)/216))).baseChange F).Point)
    (u : A.pointsOver ℂ ≃+ (((markedShort (algebraMap ℚ L ((B.c₄ : ℚ)/12)) (algebraMap ℚ L ((B.c₆ : ℚ)/216))).baseChange L).baseChange ℂ).Point)
    (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e₀ i)
    (π : I → G →+ B₀) (R Q : G) (hQ : N • Q = R) (b : I → F)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (β : killedBy N B₀ ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {T : J → Type} [∀ j, AddCommGroup (T j)]
    (pr : ∀ j, T j →+ B₀) (κ : ∀ j, (pr j).ker ≃+ Additive Fˣ)
    (S : ∀ j, B₀ → T j) (sec : ∀ j x, pr j (S j x) = x)
    (lift : ∀ j, G →+ T j) (scale : I → F)
    (center : ∀ (a : Cent) j, lift j (basis.symm (0,a)).val = ((κ j).symm (root (a j)).val).val)
    (free : ∀ i (m : ℤ), m • π i R = 0 → m = 0) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let ρ := fun j : J => fun x : G =>
      scale j.val.2 * (markedCoordinate (pr j) (κ j) (S j) (sec j) (lift j x) : F)
    (∀ σ : F →+* ℂ, ∃ relabel : ZMod N ≃+ ZMod N, ∀ (a : Cent) (j : J) (x : G),
      σ (ρ j (x+(basis.symm (0,a)).val)) = σ (ρ j x) *
        (((canonicalBettiRoot ℂ N (NeZero.ne N)).symm (relabel (a j))).val.toMul : ℂ)) ∧
    ∃ (h : I → U →+ E.ambientPoints F) (r₀ : U), r₀.val = R ∧
      (∀ i x, E.project _ (h i x) = π i x.val) ∧
      (∀ i, rankArchTorusSectionBeta E e₀ s c k (h i r₀) = b i) ∧
      (∀ i (x : U), ∃ m : ℤ, N • h i x = m • h i r₀ ∧ N • x.val = m • R) ∧
      (∀ i (x : U), N • x = 0 → π i x.val = 0 → h i x = 0) ∧
      ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (e : Fin d ≃ Col I J)
    (coord : B₀ → Fin 3 → F)
    (σ : F →+* K)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (E₁ : WeierstrassCurve K) [E₁.IsElliptic] (W₁ Z₁ : PowerSeries K) (P : B₀ →+ E₁.toAffine.Point) (inj : Function.Injective P)
    (D : AddSubgroup E₁.toAffine.Point) (param : Q484.HeightDisk.parameterDisk p K ≃+ D)
    (modelEq : E₁ = (WeierstrassCurve.map B (Int.castRingHom F)).map σ)
    (ht : ∀ (a : Row × Cent) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
    (hN : 4 < N * N)
    (hpDisk : ∀ q : Q484.HeightDisk.parameterDisk p K,
      (param q).val = Q484.HeightDisk.longGroupPoint E₁ W₁ Z₁ q.val)
    (zDisk : MarkParam I J → K)
    (hzDisk : ∀ j, ‖zDisk (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹)
    (hRDisk : ∀ i, P (π i R) = Q484.HeightDisk.longGroupPoint E₁ W₁ Z₁ (zDisk (.inl (.inl (i,0)))))
    (W : J → E.ambientPoints F → K),
      let H := D.comap P
      let V := fun j : J => fun x : U => W j (h j.val.1 x)
      ∀ (laws : ∀ (a : U), N • a = 0 →
        (∀ i, rankArchTorusRow (π i) H a.val ≠ 0 ∧ rankArchTorusRow (π i) H (R + a.val) ≠ 0) →
        ∀ j,
        let good := fun g : U => rankArchTorusRow (π j.val.1) H g.val ≠ 0
        (∀ u : U, good u → σ (ρ j u.val) / V j u ≠ 0) ∧
        (∀ u t : U, good u → good t → good (u+t) →
          σ (ρ j (u+t).val) / V j (u+t) = σ (ρ j u.val) / V j u * (σ (ρ j t.val) / V j t)) ∧
        ∃ u : U, good u ∧ σ (ρ j (R+u.val)) / V j (r₀+u) =
          NormedSpace.exp (gamma j) * (σ (ρ j u.val) / V j u)),
    ∃ (r : Row) (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : Y) (i : I), rankArchTorusRow (π i) H (orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)) =
      QuotientAddGroup.mk' H (chosenGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧
    (∀ (y : Y) (j : J),
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)
    rankArchTorusRow (π j.val.1) H g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j ⟨g,rankArchOrbitMem n Q basis _⟩ = σ (ρ j g)) ∧

    directPsiSampleMovement π R Q e β coord σ root p n basis E₁ W₁ Z₁ P D param shift zDisk := by
  intro U ρ
  have axis : ∀ a j x, x ∈ U → ρ j (x+(basis.symm (0,a)).val) =
      ρ j x * ((root (a j)).val.toMul : F) := by
    intro a j x _
    exact rankArchTowerAxisScale (pr j) (κ j) (S j) (sec j) (lift j) (scale j.val.2)
      x (basis.symm (0,a)).val (root (a j)).val (center a j)
  constructor
  · intro σ
    obtain ⟨relabel,hr⟩ := directPsiRootImages root σ
    refine ⟨relabel,?_⟩
    intro a j x
    have act : ρ j (x+(basis.symm (0,a)).val) = ρ j x * ((root (a j)).val.toMul : F) :=
      rankArchTowerAxisScale (pr j) (κ j) (S j) (sec j) (lift j) (scale j.val.2)
        x (basis.symm (0,a)).val (root (a j)).val (center a j)
    rw [act,map_mul,hr]
  obtain ⟨h,r₀,hr,proj,base,div,zero,run⟩ :=
    directPsiTowerSample (d:=d) E e₀ s c g₂ data k τ hc hs π R Q hQ b root free
  refine ⟨h,r₀,hr,proj,base,div,zero,?_⟩
  obtain ⟨card,_⟩ := rankArchGeneratedTorsion (F:=F) L B (NeZero.pos N) β φ
  intro K _ _ _ _ e coord σ p _ _ hpN n gamma hg E₁ _ W₁ Z₁ P inj D param modelEq
  have size : Nat.card {a : E₁.toAffine.Point // N • a = 0} = N^2 := by
    subst E₁
    exact rankArchGeneratedSizeActual τ σ B (NeZero.pos N) data.projC data.Λ
      data.periods data.eq data.onto data.exactness u card
  intro ht hN hpDisk zDisk hzDisk hRDisk W H V laws
  exact run e β coord σ p hpN n gamma hg basis E₁ W₁ Z₁ P inj D param size ht hN
    hpDisk zDisk hzDisk hRDisk ρ W laws axis
#print axioms directPsiTowerModelSample
end
end Q484.HeightFull
