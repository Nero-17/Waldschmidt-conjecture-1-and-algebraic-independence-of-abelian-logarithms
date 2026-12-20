import Q484.CrystalFull.TransportIntegralGlueTwo
import Q484.CrystalFull.TransportOpenCrossShift
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true

theorem transport_vertical_local_split {O M : Type*} [CommRing O] [Field M] [Algebra O M]
    (x y P Q : M) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    let t : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    (∃ (d e : R) (v : S), d+t*e = 1 ∧ d.val*P ∈ R ∧ d.val*Q ∈ R ∧
      e.val*(P/Q) ∈ R ∧ e.val*Q⁻¹ ∈ R ∧
      (1+v.val*y⁻¹)*(P/Q) ∈ S ∧ (1+v.val*y⁻¹)*Q⁻¹ ∈ S) →
    (∃ d e : R, d.val+y*e.val = 1 ∧ d.val*P ∈ R ∧ d.val*Q ∈ R ∧
      e.val*(P/Q) ∈ R ∧ e.val*Q⁻¹ ∈ R) ∧
    (∃ v : S, (1+v.val*y⁻¹)*(P/Q) ∈ S ∧ (1+v.val*y⁻¹)*Q⁻¹ ∈ S) := by
  intro R S t h
  obtain ⟨d,e,v,eq,dp,dq,eu,ev,w⟩ := h
  exact ⟨⟨d,e,congrArg Subtype.val eq,dp,dq,eu,ev⟩,v,w⟩

variable {F : Type*} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    {E : WeierstrassCurve F} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve (ResidueField O)} [D.IsElliptic] [DecidableEq D.toAffine.FunctionField]
local notation "M" => E.toAffine.FunctionField
local notation "K" => D.toAffine.FunctionField

theorem transport_vertical_local_at
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (sur : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ x, red ((a^n) x) = (β^n) (red x))
    (n : ℕ) (A : TraceAtlas E.toAffine) (B : TraceAtlas D.toAffine)
    (w : M →ₐ[F] M) (pull : K →ₐ[ResidueField O] K)
    (hw : tracePullEval A (a^n) w) (hp : tracePullEval B (β^n) pull)
    (c : O) (q : ResidueField O) (eq : residue O c = q) :
    letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap F M (algebraMap O F c)
    let s := traceGenericX D.toAffine
    let t := traceGenericY D.toAffine - algebraMap (ResidueField O) K q
    let R := Algebra.adjoin O ({x,y} : Set M)
    ∀ f : R →+* Algebra.adjoin (ResidueField O) ({s,t} : Set K),
      (∀ a : O, (f (algebraMap O R a) : K) = algebraMap (ResidueField O) K (algebraMap O (ResidueField O) a)) →
      (∀ a : R, (a:M) = x → (f a : K) = s) →
      (∀ a : R, (a:M) = y → (f a : K) = t) →
      TransportAt ((Algebra.adjoin (ResidueField O) ({s,t} : Set K)).val.toRingHom.comp f)
        (w y) (pull t) := by
  subst q
  intro x y s t R f fc fx fy
  letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
  haveI := trace_residue_closed O
  obtain ⟨U,gen,sp⟩ := (transport_vertical_marked O E D a β T g rat ne red sur spec comm).2 n
  let X : R := ⟨x,Algebra.subset_adjoin (by simp)⟩
  let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
  dsimp only [y,t]
  rw [map_sub,map_sub,w.commutes,pull.commutes]
  exact transport_open_cross_shift (algebraMap O F) (residue O) _
    (fun a => ⟨algebraMap O R a,rfl,fc a⟩) A (a^n) w hw B (β^n) pull hp U gen sp c X Y
    rfl rfl (fx X rfl) (fy Y rfl)
#print axioms transport_vertical_local_at
#print axioms transport_vertical_local_split
end Q484.Crystal

