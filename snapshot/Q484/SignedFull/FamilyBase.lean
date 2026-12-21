import Q484.Signed.CMPhysicalBase
import Q484.Division.MarkedPlace

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Mixed Q484.Division NumberField PowerSeries

variable {I J K : Type} [NontriviallyNormedField K] [CharZero K]
  [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

def CMFamilyEmbeddings {B : Type} [Field B] [NumberField B]
    (σ : B →ₐ[ℚ] K) (x : MarkParam I J → K) : Prop :=
  let place := markedPlace σ.toRingHom
  ∃ (_ : place.IsMaximal) (_ : place.LiesOver (Ideal.span {(p : ℤ)})),
    ∀ (D : Type) [Field D] [NumberField D] [Algebra B D] [FiniteDimensional B D],
    ∃ (emb : ∀ w, ↥(cmBaseClosure p σ) →ₐ[ℚ] receiveField D p place w)
      (marks : ∀ w, ↥(cmMarkField x) →ₐ[ℚ] receiveField D p place w),
      (∀ w, Isometry (emb w)) ∧ (∀ w, Isometry (marks w)) ∧
      (∀ w a, emb w (cmBasePoint p σ a) =
        algebraMap D (receiveField D p place w) (algebraMap B D a)) ∧
      (∀ w i, ‖marks w (cmMarkLift x i)‖ = ‖x i‖) ∧
      ∀ w z (t : cmBaseClosure p σ), z.val = t.val → marks w z = emb w t

set_option maxHeartbeats 2400000 in
theorem cm_family_embeddings {B : Type} [Field B] [NumberField B]
    (σ : B →ₐ[ℚ] K) (x : MarkParam I J → K) (hx : ∀ i, x i ∈ cmBaseClosure p σ) :
    CMFamilyEmbeddings p σ x := by
  have hn : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
  let place := markedPlace σ.toRingHom
  letI := markedPlace_isMaximal σ.toRingHom (Fact.out : p.Prime) hn
  letI := markedPlace_liesOver σ.toRingHom (Fact.out : p.Prime) hn
  refine ⟨inferInstance,inferInstance,?_⟩
  intro D _ _ _ _
  obtain ⟨emb,iso,base⟩ := cm_base_receive p σ D place (fun _ ha => ha)
  refine ⟨emb,cmMarkReceive x _ hx D place emb,iso,
    fun w => cmMarkReceive_isometry x _ hx D place emb w iso,base,
    fun w => cmMarkReceive_lift_norm x _ hx D place emb w iso,?_⟩
  intro w z t eq
  exact congrArg (emb w) (show cmMarkEmbedding x _ hx z = t from Subtype.ext eq)

theorem cm_number_subfield (F : Subfield K) [IsAlgClosed F] [IsScalarTower ℚ F K]
    (B : IntermediateField ℚ K) [NumberField B] : B.toSubfield ≤ F := by
  intro z hz
  have h : IsIntegral ℚ z :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨z,hz⟩ : B)).isIntegral.algebraMap
  have hm : z ∈ algebraicClosure F K := mem_algebraicClosure_iff.mpr
    (show IsIntegral F z from h.tower_top).isAlgebraic
  have hs : Function.Bijective (algebraMap F (algebraicClosure F K)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨a,ha⟩ := hs.2 ⟨z,hm⟩
  have he : (a : K) = z := congrArg Subtype.val ha
  exact he ▸ a.property

variable [LinearOrder I] [Finite I] (F : Subfield K) [IsAlgClosed F]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

set_option maxHeartbeats 4000000 in
theorem cm_family_base (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    {E : WeierstrassCurve K} {v : PowerSeries K} (chart : SigmaFormalChart E v)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h2 : E.a₂ ∈ F) (h4 : E.a₄ ∈ F) (h6 : E.a₆ ∈ F)
    (m : ℕ) (q : I → ℚ_[p]) (l s d : I → F) (D : PairIndex I → F)
    (extra : Set F) (hextra : extra.Finite) :
    let Q := fun i => (m : K) * ((l i : K) * algebraMap ℚ_[p] K (q i))
    let x := cmReceivingFrame g (bernardiSum v) Q (cmZeta E v ∘ Q)
      (fun i => (s i : K)) (fun i => (d i : K)) (fun e => (D e : K)) (E.a₂ / 3)
    ∃ B : IntermediateField ℚ K, ∃ _ : NumberField B, B.toSubfield ≤ F ∧
      E.a₁ ∈ B ∧ E.a₂ ∈ B ∧ E.a₃ ∈ B ∧ E.a₄ ∈ B ∧ E.a₆ ∈ B ∧
      (∀ i, (l i : K) ∈ B) ∧ (∀ i, (s i : K) ∈ B) ∧ (∀ i, (d i : K) ∈ B) ∧
      (∀ e, (D e : K) ∈ B) ∧ (∀ z ∈ extra, (z : K) ∈ B) ∧
      (∀ i, x i ∈ cmBaseClosure p B.val) ∧ CMFamilyEmbeddings p B.val x := by
  intro Q x
  obtain ⟨B,hB,b1,b2,b3,b4,b6,bl,bs,bd,bD,be,bx⟩ :=
    cm_physical_base p F g hg chart h1 h3 h2 h4 h6 m q l s d D extra hextra
  exact ⟨B,hB,cm_number_subfield F B,b1,b2,b3,b4,b6,bl,bs,bd,bD,be,bx,
    cm_family_embeddings p B.val x bx⟩

end Q484.Signed
