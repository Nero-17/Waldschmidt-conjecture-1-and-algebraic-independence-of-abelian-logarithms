import Q484.JointCrystal.ManyNodeWindow
import Q484.JointCrystal.ManyNodeSampled

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem ManyNodeModels.of_sampled {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    {e : Words ι m} {x : Words ι m → ℂ} {initial : Set (Words ι m → ℤ)}
    {k p b d : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (a : ℝ) (ha : 1 / (b : ℝ) ≤ a)
    (D : ℕ → IntermediateField K Ω) [∀ r, FiniteDimensional K (D r)] [∀ r, Normal K (D r)] :
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Words ι m → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)), ∀ᶠ r in atTop,
      ∀ [NeZero (N r)] (hq : q r ∣ N r) (hd : ∀ l : ↥(P r), l.val ∣ N r)
        (M : IntermediateField K Ω) [FiniteDimensional K M] [IsGalois K M]
        [NumberField M] [IsScalarTower ℚ K M] [Fintype (M ≃ₐ[K] M)],
        D r ≤ M → Module.finrank K M ≤ Module.finrank K (D r) * N r ^ (4 * (Fintype.card ι + 1)) →
        ∀ act : (M ≃ₐ[K] M) →* CoordinateAut (Words ι m) (N r),
        (∀ g : Ω ≃ₐ[K] Ω, act (g.restrictNormal M) = manyNodeFiniteAct betti m (N r) (NeZero.ne _) g) →
        ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
        let S := samplingSubgroup e (P r) hq hd (fun l => pulledGraph (h r l) (z l))
        (Finset.univ.image (fun g : M ≃ₐ[K] M =>
          S.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N r ^ (4 * (Fintype.card ι + 1)) →
        Nonempty (NodeOrbitData e (P r) hq hd (F r) (B r) (h r) act
          (Q484.Scales.count b r (j r)) (window b r (j r)) z ((degree b r (j r) : ℝ)^(-a)))) →
    Nonempty (ManyNodeModels betti e x initial k b d j q P) := by
  classical
  intro F N W build
  choose B h using fun r (l : ↥(P r)) => Submodule.exists_isCompl (W r l)
  letI : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l) :=
    fun r l => by
      letI : Finite (B r l →ₗ[ZMod l.val] W r l) :=
        Finite.of_injective (fun f : B r l →ₗ[ZMod l.val] W r l => ⇑f)
          (fun _ _ he => LinearMap.ext (congrFun he))
      exact Fintype.ofFinite _
  refine ⟨{ a := a, ha := ha, B := B, h := h, models := ?_ }⟩
  intro F' N'
  filter_upwards [sel,build B h] with r hs hr
  obtain ⟨_,_,_,_,_,hn,hq,hd,_⟩ := hs.sampling
  letI : NeZero (N r) := ⟨hn.ne'⟩
  obtain ⟨M,fd,gal,nf,tower,fin,le,deg,act,agree,_,bound,finish⟩ :=
    manyNodeSampled betti e (P r) (F r) (B r) (h r)
      (Q484.Scales.count b r (j r)) (window b r (j r)) ((degree b r (j r) : ℝ)^(-a))
      (N r) (q r) (D r) hq hd
  exact finish fun z => hr hq hd M le deg act agree z (bound z)

#print axioms ManyNodeModels.of_sampled
end Q484.JointCrystal
