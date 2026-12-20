import Q484.SingleCrystal.ChainNodeArchGridsSource
import Q484.HeightFull.MarkedUnitSectionBaseChange
open Filter Topology Q484.Height.MarkedProjection
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Finset NumberField
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace ArchGridsSource
variable {K : Type} [Field K] [NumberField K] (D : ArchGridsSource) (M : ManyNodeVectorModel K)
theorem marked {J : Type} [Fintype J] (A : D.Anchor J) (c s : J → ℂ) :
    ∃ C L H : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 1 ≤ H ∧
    ∀ {F Z B : Type} [Field F] [NumberField F] [Algebra K F] [AddCommGroup Z] [AddCommGroup B]
    {N : ℕ} [NeZero N] {τ : F →+* ℂ} {X : M.A.pointsOver F → F}
    (e : D.Embed M τ X) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (E : SigmaExtension B F) (iota : B →+ D.T) (log : B → ℂ)
    (_law : ∀ a, D.π (log a) = iota a)
    (_realize : ∀ a b d, τ ((E.μ a b d).toMul : F) =
      sigmaMultiply D.S (log a) (log b) (log d))
    (φ : M.A.pointsOver F →+ B) (mark : J → M.A.pointsOver F)
    (T : J → Type) [∀ j, AddCommGroup (T j)]
    (pr : ∀ j, T j →+ M.A.pointsOver F) (lift : ∀ j, Z →+ T j)
    (κ : ∀ j, (pr j).ker ≃+ Additive Fˣ)
    (sec : ∀ j, M.A.pointsOver F → T j) (hs : ∀ j x, pr j (sec j x) = x)
    (P₀ : Z) (a : J → F)
    (pv : Z →+ M.E.ambientPoints F) (base : Z → M.A.pointsOver F),
    (∀ z, base z = M.E.project _ (pv z)) →
    (∀ j z, pr j (lift j z) = base z) →
    (∀ j a b, κ j ⟨sec j a + sec j b - sec j (a+b), by
      change pr j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = E.μ (φ a) (φ b) (φ (mark j))) →
    (∀ y, iota (φ y) = e.emb y) →
    (∀ j, e.emb (base P₀) = D.π (A.z j)) →
    (∀ j, τ (MarkedUnit.markedCoordinate (pr j) (κ j) (sec j) (hs j) (lift j P₀) : F) = c j) →
    (∀ j, τ (a j) = s j) → (∀ j, e.emb (mark j) = D.π (A.w j)) →
    e.mapV (pv P₀) = D.expV (A.Z,A.W) →
    ∀ {R : Type} (valid : R → Prop) (m : R → ZMod N) (v : R → Z),
    (∀ r, valid r → N • v r = (m r).val • P₀) →
    ArchRowGrid τ β X mark valid (fun r => base (v r)) (fun r => M.value (pv (v r)))
      (fun r j => a j * (MarkedUnit.markedCoordinate (pr j) (κ j) (sec j) (hs j) (lift j (v r)) : F))
      C L H (Fintype.card (Option (Bool × J))) := by
  obtain ⟨C,L,H,hc,hl,hh,g⟩ := chainNodeArchMarked D.π D.Λ D.quasi D.onto D.hinj D.exactness
    D.P.a D.P.b D.eqP D.span D.P D.eqP D.expV D.sectionV D.inc D.ζ D.ch D.vertical
    D.periodV D.proj A.Z A.W D.reg D.pole D.K D.hK D.cover D.S D.U D.h D.hu D.hz A.w A.z c s A.nz
  refine ⟨C,L,H,hc,hl,hh,?_⟩
  intro F Z B _ _ _ _ _ N _ τ X e β E iota log law realize φ mark T _ pr lift κ sec hs P₀ a pv base
    hbase hpr hμ comm hz hc' ha he hV R valid m v hv
  refine g τ β e.emb e.inj X e.xeq mark valid _ _ _ E iota log law realize φ T pr lift κ sec hs
    P₀ a (fun r => (m r).val) v hμ comm (fun j => by rw [hpr]; exact hz j) hc' ha he ?_
  intro r hr
  refine ⟨(ZMod.val_lt _).le,hv r hr,fun j => hpr j _,fun _ => rfl,?_⟩
  rw [hbase]
  intro hn
  rw [e.readV _ hn,← map_nsmul,← map_nsmul,hv r hr,map_nsmul,map_nsmul,hV]
#print axioms marked
end ArchGridsSource
end Q484.JointCrystal
