import Q484.CrystalFull.JetLabelLift
namespace Q484.ChartPhysical
open Q484.CrystalFull Q484.Height
variable {G H J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J] {N : ℕ}

theorem threeGridPlaceLabelsN7 (g : G →+ H) (inj : Function.Injective g)
    (e : killedBy N H ≃+ killedBy N J) :
    ∃ r : G → J,
      (∀ P Q, N • P = 0 → N • Q = 0 → r (P+Q) = r P + r Q) ∧
      (∀ P, N • P = 0 → N • r P = 0) ∧
      (∀ P, N • P = 0 → P ≠ 0 → r P ≠ 0) ∧
      (∀ P Q, N • P = 0 → N • Q = 0 → r P = r Q → P = Q) ∧
      (∀ P, N • P = 0 → jetLabelPoint e (r P) = g P) := by
  let r := fun P => jetLabelPoint e.symm (g P)
  have val (P : G) (hp : N • P = 0) :
      r P = (e ⟨g P,by change N • g P = 0; rw [← map_nsmul,hp,map_zero]⟩).val :=
    jetLabelPoint_val e.symm (g P) (by rw [← map_nsmul,hp,map_zero])
  have killed (P : G) (hp : N • P = 0) : N • r P = 0 := by
    rw [val P hp]
    exact (e ⟨g P,by change N • g P = 0; rw [← map_nsmul,hp,map_zero]⟩).property
  have back (P : G) (hp : N • P = 0) : jetLabelPoint e (r P) = g P := by
    rw [jetLabelPoint_val e _ (killed P hp)]
    have eq : (⟨r P,killed P hp⟩ : killedBy N J) =
        e ⟨g P,by change N • g P = 0; rw [← map_nsmul,hp,map_zero]⟩ := Subtype.ext (val P hp)
    rw [eq,e.symm_apply_apply]
  have one (P Q : G) (hp : N • P = 0) (hq : N • Q = 0) (h : r P = r Q) : P = Q :=
    inj ((back P hp).symm.trans ((congrArg (jetLabelPoint e) h).trans (back Q hq)))
  have plus (P Q : G) (hp : N • P = 0) (hq : N • Q = 0) : r (P+Q) = r P + r Q := by
    rw [val _ (by rw [nsmul_add,hp,hq,add_zero]),val P hp,val Q hq]
    exact congrArg Subtype.val ((congrArg e (show
      (⟨g (P+Q),by change N • g (P+Q) = 0; rw [← map_nsmul,nsmul_add,hp,hq,add_zero,map_zero]⟩ : killedBy N H) =
      ⟨g P,by change N • g P = 0; rw [← map_nsmul,hp,map_zero]⟩ + ⟨g Q,by change N • g Q = 0; rw [← map_nsmul,hq,map_zero]⟩
      from Subtype.ext (map_add g P Q))).trans (map_add e _ _))
  refine ⟨r,plus,killed,?_,one,back⟩
  intro P hp np h
  have hz := plus 0 0 (smul_zero _) (smul_zero _)
  rw [zero_add] at hz
  exact np (one P 0 hp (smul_zero _) (h.trans (add_left_cancel ((add_zero (r 0)).trans hz))))

#print axioms threeGridPlaceLabelsN7
end Q484.ChartPhysical

