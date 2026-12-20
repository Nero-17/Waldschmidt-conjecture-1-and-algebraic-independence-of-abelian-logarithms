import Q484.SingleCrystal.ChainNodeArchUniform
import Q484.SingleCrystal.ChainVectorDouble
open Filter Topology Q484.Height.MarkedProjection
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Finset NumberField
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

structure ArchGridsSource where
  T : Type
  G : Type
  [addT : AddCommGroup T]
  [addG : AddCommGroup G]
  π : ℂ →+ T
  Λ : ℤ × ℤ →+ ℂ
  quasi : ℤ × ℤ →+ ℂ
  onto : Function.Surjective π
  hinj : Function.Injective Λ
  exactness : ∀ w, π w = 0 ↔ ∃ a, Λ a = w
  P : FW.Periods
  eqP : ∀ k, Λ k = FW.period P k
  span : ∀ z : ℂ, ∃ a b : ℝ, z = a * P.a + b * P.b
  expV : ℂ × ℂ →+ G
  sectionV : T → G
  inc : ℂ →+ G
  ζ : ℂ → ℂ
  ch : ∀ a b, π a ≠ 0 → expV (a,b + ζ a) = sectionV (π a) + inc b
  vertical : ∀ a, expV (0,a) = 0 → a = 0
  periodV : ∀ k, expV (Λ k,quasi k) = 0
  proj : ∀ a b, expV (a,b) = 0 → π a = 0
  reg : ∀ p, π p ≠ 0 → ContinuousAt ζ p
  pole : ∀ p, π p = 0 → ∃ g : ℂ → ℂ, ContinuousAt g p ∧ ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z
  K : Set ℂ
  hK : IsCompact K
  cover : ∀ t, ∃ z ∈ K, π z = t
  S : ℂ → ℂ
  U : ℂ → ℂ
  h : SigmaPeriods S Λ quasi
  hu : Continuous U
  hz : ∀ z, S z = 0 → π z = 0
attribute [instance] ArchGridsSource.addT ArchGridsSource.addG

namespace ArchGridsSource
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (D : ArchGridsSource) (M : ManyNodeVectorModel K)
structure Embed (τ : F →+* ℂ) (X : M.A.pointsOver F → F) where
  emb : M.A.pointsOver F →+ D.T
  inj : Function.Injective emb
  xeq : ∀ b z, b ≠ 0 → D.π z = emb b → D.S z ≠ 0 → τ (X b) = D.U z / D.S z ^ 2
  mapV : M.E.ambientPoints F →+ D.G
  readV : ∀ y, M.E.project _ y ≠ 0 →
    D.sectionV (emb (M.E.project _ y)) + D.inc (τ (M.value y)) = mapV y

structure Anchor (J : Type) where
  Z : ℂ
  W : ℂ
  w : J → ℂ
  z : J → ℂ
  nz : ∀ j, D.S (w j) ≠ 0

theorem pure :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
    ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] {N : ℕ} [NeZero N]
    {τ : F →+* ℂ} {X : M.A.pointsOver F → F}
    (e : D.Embed M τ X) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    {R : Type} (valid : R → Prop) (pt : R → M.A.pointsOver F), (∀ r, valid r → N • pt r = 0) →
    ArchRowGrid τ β X (fun j : Empty => j.elim) valid pt
      (fun r => M.value (M.pure β (pt r))) (fun _ j => j.elim) C L 1 1 := by
  obtain ⟨C,L,hc,hl,g⟩ := chainNodeArchPure D.π D.Λ D.quasi D.onto D.hinj D.exactness
    D.P.a D.P.b D.eqP D.span D.P D.eqP D.expV D.sectionV D.inc D.ζ D.ch D.vertical
    D.periodV D.proj D.reg D.pole D.K D.hK D.cover D.S D.U D.h D.hu D.hz
  refine ⟨C,L,hc,hl,?_⟩
  intro F _ _ _ N _ τ X e β R valid pt hpt
  apply g τ β e.emb e.inj X e.xeq
  intro r hr hn
  obtain ⟨hp,hk⟩ := manyNodeVectorPure M.E M.e β ⟨pt r,hpt r hr⟩
  have he : M.E.project _ (M.pure β (pt r)) = pt r ∧ N • M.pure β (pt r) = 0 := by
    unfold ManyNodeVectorModel.pure
    rw [dif_pos (hpt r hr)]
    exact ⟨hp,hk⟩
  have hv := e.readV (M.pure β (pt r)) (by rw [he.1]; exact hn)
  rw [he.1] at hv
  rw [hv,← map_nsmul,he.2,map_zero]

#print axioms pure
end ArchGridsSource
end Q484.JointCrystal
