import Q484.Crystal.PDEnvelope
import Q484.Crystal.BaseChange
import Q484.Crystal.LevelComparison

namespace Q484.Crystal.N22
noncomputable section
open DividedPowers
open scoped TensorProduct

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The lifted affine is its own relative envelope, functorially even at
nonreduced levels. No cancellation by the prime is needed. -/
theorem affineEnvelope {I : Ideal R} {J : Ideal S}
    (h : DividedPowers I) (p : R) (hp : I = Ideal.span {p})
    (f : R →+* S) (hj : J = I.map f) :
    ∃ k : DividedPowers J, h.IsDPMorphism k f ∧
      (∀ k' : DividedPowers J, h.IsDPMorphism k' f → k = k') ∧
      ∀ {L : Ideal T} (l : DividedPowers L) (g : S →+* T),
        h.IsDPMorphism l (g.comp f) → ∃! u : DPMorphism k l, u.toRingHom = g := by
  obtain ⟨k,hk⟩ := principalPD_exists h p hp f hj
  exact ⟨k,hk,fun k' hk' => inducedPD_unique h k k' f hj hk hk',
    fun {_} l g hg => relativePDEnvelope h k f hj hk l g hg⟩

section
variable [Algebra R S]
  {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {X Y : Type*} [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

/-- Only the pullback on crystalline cohomology is used. In particular
no morphism between the two chosen smooth lifts is required. -/
theorem reductionPullback
    (a : (S ⊗[R] A) ≃ₗ[S] X) (b : (S ⊗[R] B) ≃ₗ[S] Y)
    (pull : B →ₗ[R] A) :
    ∃! u : Y →ₗ[S] X, ∀ z, u (b z) = a (pull.baseChange S z) := by
  refine ⟨a.toLinearMap.comp ((pull.baseChange S).comp b.symm.toLinearMap), ?_, ?_⟩
  · intro z
    simp
  · intro u hu
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := b.surjective y
    simpa using hu z

variable {U V W H : Type*} [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup H] [Module R H]
  {d : U →ₗ[R] V} {e : V →ₗ[R] W} {i : H →ₗ[R] V} {π : V →ₗ[R] H}
  {s : V →ₗ[R] U} {t : W →ₗ[R] V}

theorem cechPullback (h : SplitMiddle d e i π s t)
    (b : (S ⊗[R] B) ≃ₗ[S] Y) (pull : B →ₗ[R] SplitMiddle.H1 h.complex) :
    ∃! u : Y →ₗ[S] SplitMiddle.H1 (h.change S).complex,
      ∀ z, u (b z) = SplitMiddle.comparison S h (pull.baseChange S z) :=
  reductionPullback (SplitMiddle.comparison S h) b pull
end

section
variable {M N : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]

theorem pullbackLimit (r : ∀ n, M (n+1) →ₗ[R] M n)
    (s : ∀ n, N (n+1) →ₗ[R] N n) (f : ∀ n, N n →ₗ[R] M n)
    (hf : ∀ n x, r n (f (n+1) x) = f n (s n x)) :
    ∃! u : compatibleLevels s →ₗ[R] compatibleLevels r,
      ∀ x n, (u x).val n = f n (x.val n) := by
  let u : compatibleLevels s →ₗ[R] compatibleLevels r :=
    { toFun := fun x => ⟨fun n => f n (x.val n),
        fun n => (hf n _).trans (congrArg (f n) (x.property n))⟩
      map_add' := fun x y => Subtype.ext (funext fun n => map_add (f n) (x.val n) (y.val n))
      map_smul' := fun a x => Subtype.ext (funext fun n => map_smul (f n) a (x.val n)) }
  exact ⟨u,fun _ _ => rfl,fun v hv => LinearMap.ext fun x =>
    Subtype.ext (funext fun n => hv x n)⟩
end
end
end Q484.Crystal.N22
