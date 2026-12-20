import Q484.HeightFull.MarkedUnitSection
import Q484.HeightFull.MarkedDeletion
namespace Q484.Height
open MarkedProjection MarkedUnit
set_option maxHeartbeats 1400000
variable {L F B Z R I : Type} [Field L] [Field F] [Algebra L F] [AddCommGroup B]
  [MulAction (F ≃ₐ[L] F) Z] [DistribMulAction (F ≃ₐ[L] F) B]
  {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, AddCommGroup (T i j)]
  [∀ i j, DistribMulAction (F ≃ₐ[L] F) (T i j)]
  (π : ∀ i j, T i j →+ B) (κ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
  (S : ∀ i j, B → T i j) (hs : ∀ i j b, π i j (S i j b) = b)
  (lift : ∀ i j, Z → T i j)

noncomputable def hpMarkedTor (_r : R) (z : Z) (_Y : Bool → Fin 2 → B) :
    ∀ i, Labels J i → F
  | .inl i, j => let j : J i := j; (markedCoordinate (π i j) (κ i j) (S i j) (hs i j) (lift i j z) : F)
  | .inr _, j => Empty.elim j

theorem hpMarkedTor_galois (base : Z → I → B) (mark : ∀ i, J i → B)
    (proj : ∀ i j z, π i j (lift i j z) = base z i)
    (hl : ∀ (g : F ≃ₐ[L] F) i j z, lift i j (g • z) = g • lift i j z)
    (hb : ∀ (g : F ≃ₐ[L] F) z i, g • base z i = base (g • z) i)
    (section_map : ∀ (g : F ≃ₐ[L] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (kernel_map : ∀ (g : F ≃ₐ[L] F) i j (x y : (π i j).ker), g • x.val = y.val →
      g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) :
    ∀ (g : F ≃ₐ[L] F) (r : R) z (Y : Bool → Fin 2 → B), Good (base z) mark →
      (∀ s i, Y s i ≠ 0) → ∀ i j, g (hpMarkedTor π κ S hs lift r z Y i j) =
        hpMarkedTor π κ S hs lift r (g • z) (fun s i => g • Y s i) i j := by
  intro g r z Y good _ i j
  cases i with
  | inr _ => exact Empty.elim j
  | inl i =>
    change J i at j
    unfold hpMarkedTor markedCoordinate
    apply kernel_map g i j
    dsimp only
    rw [smul_sub,proj,proj,section_map g i j _ (good i).1 ((good i).2 j).1
      ((good i).2 j).2,hb,hl]
#print axioms hpMarkedTor_galois
end Q484.Height


