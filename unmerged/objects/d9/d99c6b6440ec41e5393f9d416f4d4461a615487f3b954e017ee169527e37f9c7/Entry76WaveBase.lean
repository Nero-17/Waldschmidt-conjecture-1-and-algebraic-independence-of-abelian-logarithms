import Q484.JointCrystal.Entry75SchemeCoeffs
import Q484.JointCrystal.Entry75WaveWindow

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal IsLocalRing
set_option maxHeartbeats 3600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    {T₀ : Type} [NormedField T₀] [CharZero T₀] [Algebra L T₀] [IsScalarTower ℚ L T₀] [IsAlgClosed T₀]

/-- The graph, pullback and cohomology refer to a single lift.  No window
statement or comparison with a complex period matrix is assumed. -/
def Entry76WaveBase (E : WeierstrassCurve L) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (cohom : Module.End L (transportH1 E)) (d b : ℕ) (A : Matrix (Fin 2) (Fin 2) L)
    (prime : ℕ) [Fact prime.Prime] (Bp : Matrix (Fin 2) (Fin 2) T₀) : Prop :=
  Bp.det = 1 ∧
  (∃ U : Bool × Bool → MvPolynomial Bool L, represents E U α) ∧
  (∃ (_ : DecidableEq E.toAffine.FunctionField) (atlas : TraceAtlas E.toAffine)
    (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField),
    tracePullEval atlas α pull ∧ transportCohomRealizes E E pull cohom ∧
    A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E cohom * traceGauge (E.b₂/12)) ∧
  ∃ (k : Type) (_ : Field k) (_ : CharP k prime) (_ : DecidableEq k)
    (Y : WeierstrassCurve k) (_ : Y.IsElliptic)
    (β δ : AddMonoid.End Y.toAffine.Point) (red : E.toAffine.Point →+ Y.toAffine.Point),
    Function.Surjective red ∧ (∀ x, red (α x) = β (red x)) ∧
    (∀ n : ℤ, ∃ x, β x ≠ n • x) ∧ (∀ x, δ (β x) = d • x) ∧
    ∀ x, (1-δ) ((1-β) x) = b • x

theorem Entry76WaveBase.short {E : WeierstrassCurve L} [E.IsElliptic]
    {α : AddMonoid.End E.toAffine.Point} {cohom : Module.End L (transportH1 E)}
    {d b : ℕ} {A : Matrix (Fin 2) (Fin 2) L} {prime : ℕ} [Fact prime.Prime]
    {Bp : Matrix (Fin 2) (Fin 2) T₀} (h : Entry76WaveBase E α cohom d b A prime Bp) :
    A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E cohom * traceGauge (E.b₂/12) := by
  obtain ⟨_,_,⟨_,_,_,_,_,eq⟩,_⟩ := h
  exact eq

theorem Entry76WaveBase.nonScalar {E : WeierstrassCurve L} [E.IsElliptic]
    {α : AddMonoid.End E.toAffine.Point} {cohom : Module.End L (transportH1 E)}
    {d b : ℕ} {A : Matrix (Fin 2) (Fin 2) L} {prime : ℕ} [Fact prime.Prime]
    {Bp : Matrix (Fin 2) (Fin 2) T₀} (h : Entry76WaveBase E α cohom d b A prime Bp) :
    ∀ n : ℤ, ∃ x, α x ≠ n • x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,β,_,red,surj,comm,ns,_,_⟩ := h
  intro n
  obtain ⟨x,hx⟩ := ns n
  obtain ⟨y,rfl⟩ := surj x
  refine ⟨y,fun he => hx ?_⟩
  rw [← comm,he,map_zsmul]

#print axioms Entry76WaveBase.short
#print axioms Entry76WaveBase.nonScalar
theorem Entry76WaveBase.wave {E : WeierstrassCurve L} [E.IsElliptic]
    {α : AddMonoid.End E.toAffine.Point} {cohom : Module.End L (transportH1 E)}
    {d b : ℕ} {A : Matrix (Fin 2) (Fin 2) L} {prime : ℕ} [Fact prime.Prime]
    {Bp : Matrix (Fin 2) (Fin 2) T₀} (h : Entry76WaveBase E α cohom d b A prime Bp) :
    entry75WaveWindow E α cohom d b A prime Bp := by
  obtain ⟨det,⟨U,graph⟩,⟨dec,atlas,pull,ev,act,eq⟩,k,_,_,_,Y,_,β,δ,red,surj,comm,ns,dual,diff⟩ := h
  haveI : Nontrivial Y.toAffine.Point := by
    obtain ⟨x,hx⟩ := ns 0
    exact ⟨β x, (0 : ℤ) • x, hx⟩
  letI := dec
  have lift : LiftShortAction E α A := ⟨dec,atlas,pull,cohom,ev,act,eq⟩
  have coeffs := entry75SpecialCoeffs E α lift β red surj comm ns _ d (entry75Dual β δ d b dual diff)
  unfold entry75WaveWindow
  intro I K _ _ _ _ _ _ _ _ W W₀ _ href _ _ reference moving
  refine entry75WaveWindowOfActual E α cohom d b A prime Bp det ?_ W W₀ href reference moving
  unfold entry75ActualWindow
  intro I₂ K₂ _ _ _ _ _ _ _ _ W₂ W₃ _ href₂ _ _ reference₂ moving₂
  exact
    (entry75ActualWindowOfCoeffs E α cohom d b A prime lift
      (fun σ C X hb inter => coeffs σ C X hb inter) U graph atlas pull ev act) W₂ W₃ href₂ reference₂ moving₂

#print axioms Entry76WaveBase.wave
end Q484.Katz


