import Q484.JointCrystal.ManyStreamReduction
import Q484.JointCrystal.ManyRealCostOrdered

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open Q484.Division Q484.Readout Q484.MovingCompare
attribute [local instance] primeFact weierstrassAction
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem ManyStreamModels.of_ordered {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    {e : Words ι m} {x : Words ι m → ℂ} {initial : Set (Words ι m → ℤ)}
    {k p b d : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (a : ℝ) (ha : 1 / (b : ℝ) ≤ a)
    (c : ℝ) (hc : 0 < c) (deg : ℕ) (ell : ∀ i, (E i).IsElliptic)
    (S₀ : Finset ℕ) (hs₀ : ∀ p ∈ S₀, Nat.Prime p)
    (D : ℕ → IntermediateField K Ω) [∀ r, FiniteDimensional K (D r)]
    [∀ r, NumberField (D r)] [∀ r, IsGalois K (D r)] (u : ℕ) :
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ᶠ r in atTop, Module.finrank K (D r) ≤ N r ^ u ∧
      unramifiedOutside K (D r) (S₀ ∪ (N r).primeFactors)) →
    (∀ S : Finset ℕ, S₀ ⊆ S → (∀ p ∈ S, Nat.Prime p) →
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Words ι m → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)), ∀ᶠ r in atTop,
      ∀ [NeZero (N r)] (hq : q r ∣ N r) (hd : ∀ l : ↥(P r), l.val ∣ N r)
        (M : IntermediateField K Ω) [FiniteDimensional K M] [IsGalois K M]
        [NumberField M] [IsScalarTower ℚ K M] [Fintype (M ≃ₐ[K] M)],
        D r ≤ M → Module.finrank K M ≤ N r ^ (u + 4 * (Fintype.card ι + 1)) →
        unramifiedOutside K M (S ∪ (N r).primeFactors) →
        (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
          divisionBoundConstant K S * (N r : ℝ) ^ (u + 4 * (Fintype.card ι + 1) + 1) →
        ∀ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) (N r),
        (∀ g : Ω ≃ₐ[K] Ω, ρ (g.restrictNormal M) = manyNodeLetterAct betti (N r) (NeZero.ne _) g) →
        (∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti (N r) (ρ (g.restrictNormal M) x) i t =
          torsionTranslate (N r) g (manyNodeDecode betti (N r) x i t)) →
        let act := (orderedTensor (ZMod (N r)) (Q484.CrystalFull.Letter ι) (2*m)).comp ρ
        Q484.Local.complexBallApproximation M ∧
        ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
        let H := samplingSubgroup e (P r) hq hd (fun l => pulledGraph (h r l) (z l))
        (Finset.univ.image (fun g : M ≃ₐ[K] M =>
          H.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N r ^ (4 * (Fintype.card ι + 1)) →
        let s := sampledIndex (F r) (P r) (q r)
        let event := fun g : M ≃ₐ[K] M => complementEvent (W r) (B r) (h r)
          (fun l => reduceRepresentation (hd l) act) (Q484.Scales.count b r (j r)) g z
        (badSet event).Nonempty → Nonempty (OrbitStream event (auxU k s) s deg
          ((s : ℝ)*smoothR s^c) (smoothR s) (precision a s (degree b r (j r))))) →
    ManyStreamModels betti e x initial k b d j q P := by
  classical
  intro F N W base build
  obtain ⟨S,sub,pr,layers⟩ := many_real_cost_ordered betti ell S₀ hs₀
  refine ⟨a,c,deg,ha,hc,?_⟩
  intro B h
  filter_upwards [sel,base,build S sub pr B h] with r hs hbase hr
  intro s n nz hq hd
  obtain ⟨M,fd,gal,nf,tower,fin,le,rank,unram,price,fixed,ρ,hρ,decode,aux⟩ :=
    layers (N r) (D r) u hbase.1 hbase.2
  obtain ⟨_,_,pool⟩ := aux m
  obtain ⟨agree,graphs⟩ := pool (P r) hd
  obtain ⟨bound,_⟩ := graphs e (q r) hq (F r) (B r) (h r)
  obtain ⟨fw,stream⟩ := hr hq hd M le rank unram price ρ hρ decode
  exact ⟨M,fd,gal,nf,tower,fin,_,agree,fw,fun z => stream z (bound z)⟩

#print axioms ManyStreamModels.of_ordered
end Q484.JointCrystal
