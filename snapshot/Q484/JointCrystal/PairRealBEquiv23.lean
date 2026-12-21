import Q484.JointCrystal.PairRealJetInputN7
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.CrystalFull Q484.CompareFull
attribute [local instance] weierstrassAction

theorem pairRealBEquiv23 {S L F : Type} [Fintype S] [DecidableEq S]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [DecidableEq F] {d N : ℕ} [NeZero N]
    {W : Option S → WeierstrassCurve.Affine L}
    (π : (F ≃ₐ[L] F) → (Fin d → ZMod N) ≃ (Fin d → ZMod N))
    (pts : (Fin d → ZMod N) → ManyNodePoints W F N)
    (hp : ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j))
    (read : ManyNodePoints W F N → Option S × Fin 2 → F)
    (natural : ∀ (g : F ≃ₐ[L] F) (p : ManyNodePoints W F N) i,
      g (read p i) = read (fun a b => torsionTranslate N g (p a b)) i) :
    ∀ g y, manyPairValid pts y → ∀ i, g (read (pts y) i) = read (pts (π g y)) i := by
  intro g y _ i
  have eq : pts (π g y) = fun a b => torsionTranslate N g (pts y a b) :=
    funext fun a => funext fun b => hp g y a b
  rw [eq]
  exact natural g (pts y) i

#print axioms pairRealBEquiv23
end Q484.JointCrystal
