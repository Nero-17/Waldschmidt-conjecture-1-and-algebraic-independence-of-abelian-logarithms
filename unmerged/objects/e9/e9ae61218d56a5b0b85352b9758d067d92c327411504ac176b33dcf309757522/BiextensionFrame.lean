import Q484.HeightFull.WeilFrame
import Q484.HeightFull.BaerDescent
import Q484.HeightFull.EquivariantDescent
import Q484.HeightFull.BiextensionDescent
import Q484.Height.RigidFrame
namespace Q484.Height

variable {A T L Γ : Type} [AddCommGroup A] [AddCommGroup T] [Field L]
  [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T]
  (N : ℕ) (P : A) (q : PullIndex N P) (base : ∀ g : Γ, g • P = P)
  (i : Additive Lˣ →+ T) (p : T →+ A)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

structure BiextensionFibres where
  H : PullIndex N P → Type
  [groupH : ∀ r, AddCommGroup (H r)]
  π : ∀ r, H r →+ A
  j : ∀ r, Additive Lˣ →+ H r
  surj : ∀ r, Function.Surjective (π r)
  inj : ∀ r, Function.Injective (j r)
  ker : ∀ r x, π r x = 0 ↔ ∃ m, j r m = x
  θ : ∀ r, H r →+ T
  overBaseMap : ∀ r x, p (θ r x) = π r x
  scalar : ∀ r m, θ r (j r m) = i (N • m)
  lift : ∀ g : Γ, H q →+ H (pullIndexTranslate N P base g q)
  comm : ∀ (g : Γ) h, g • π q h = π (pullIndexTranslate N P base g q) (lift g h)
  natural : ∀ (g : Γ) h, θ (pullIndexTranslate N P base g q) (lift g h) = g • θ q h
  K : killedBy N A → Type
  [groupK : ∀ t, AddCommGroup (K t)]
  s : ∀ t, K t →+ A
  k : ∀ t, Additive Lˣ →+ K t
  full : ∀ t, Function.Surjective (s t)
  mono : ∀ t, Function.Injective (k t)
  exactK : ∀ t x, s t x = 0 ↔ ∃ m, k t m = x
  χ : ∀ t, K t →+ Additive Lˣ
  scale : ∀ t m, χ t (k t m) = N • m
  weil : ∀ t (a : killedBy N A) y, s t y = a.val → N • y = 0 → χ t y = (e a t).val
  F : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val →
    baerFibre (π q) (s t) →+ H r
  first : ∀ r t h z, π r (F r t h z) = π q z.val.1
  second : ∀ r t h z, θ r (F r t h z) = θ q z.val.1 + i (χ t z.val.2)

attribute [instance] BiextensionFibres.groupH BiextensionFibres.groupK

set_option maxHeartbeats 3000000 in
theorem rigid_of_biextension (D : BiextensionFibres N P q base i p e)
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (div : Function.Surjective (fun m : Additive Lˣ => N • m)) :
    Nonempty (RigidFrame N P q base i p e) := by
  choose φ hφ overBaseMap using fun r => biextension_descent N (D.j r) (D.π r) i p (D.θ r)
    (D.surj r) (D.inj r) hi (D.ker r) hex (D.overBaseMap r) (D.scalar r) div
  let zeroInc : Additive Lˣ →+ (A × Additive Lˣ) := (0 : Additive Lˣ →+ A).prod (AddMonoidHom.id _)
  let fst : (A × Additive Lˣ) →+ A := AddMonoidHom.fst _ _
  have hz : Function.Injective zeroInc := fun _ _ h => congrArg Prod.snd h
  have hk (x : A × Additive Lˣ) : fst x = 0 ↔ ∃ m, zeroInc m = x := by
    constructor
    · intro h
      exact ⟨x.2,Prod.ext h.symm rfl⟩
    · rintro ⟨m,rfl⟩
      rfl
  let θ := fun t => (D.s t).prod (D.χ t)
  have scale (t) (m) : θ t (D.k t m) = zeroInc (N • m) :=
    Prod.ext ((D.exactK t _).mpr ⟨m,rfl⟩) (D.scale t m)
  choose ψ hψ pr using fun t => biextension_descent N (D.k t) (D.s t) zeroInc fst (θ t)
    (D.full t) (D.mono t) hz (D.exactK t) hk (fun _ => rfl) (scale t) div
  have surj (r) := pullDiagonal_surjective N (D.π r) (D.j r) (D.surj r) (D.ker r) div
  have full (t) := pullDiagonal_surjective N (D.s t) (D.k t) (D.full t) (D.exactK t) div
  refine ⟨{
    H := D.H
    π := D.π
    φ := φ
    respectsBase := overBaseMap
    lift := D.lift
    comm := D.comm
    equiv := fun g => equivariantDescent N _ _ _ _ _ _ g (D.lift g) (D.comm g)
      (D.natural g) (hφ q) (hφ _) (surj q)
    baer := {
      K := D.K
      s := D.s
      ψ := ψ
      overBase := pr
      frame := fun t => weil_translation_frame N (D.s t) (θ t) (ψ t) e
        (D.full t) (full t) (hψ t) t (D.weil t)
      F := D.F
      base := D.first
      compat := fun r t h => baer_descent N _ _ _ (D.F r t h) (D.first r t h)
        i (D.θ q) (θ t) (D.θ r) (D.second r t h) _ _ _ (hφ q) (hψ t) (hφ r)
        (surj q) (full t)
    }
  }⟩

end Q484.Height

