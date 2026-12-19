import ZilberPink.RelativePuncturesRegion

/-!
# Exactness in a family of punctured lines

Motion of the roots over a loop compares the loop with a vertical one.
Its horizontal edge contracts when the parameter projection contracts.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Function Coordinates unitInterval Path.Homotopic.Quotient

variable {d k : ℕ} {U : Set (Vec d)} {f : Polynomial (Poly (d+k))} (hm : f.Monic)
  (x : base U k)

theorem vertical_tube (γ : Path (tubeSection U hm x) (tubeSection U hm x))
    (hg : ∀ t, (γ t).val ∈ overGood f)
    (hn : mk (γ.map (tubeProj U f).continuous) = refl (baseProj U x)) :
    ∃ α : Path (fiberPoint hm x.val) (fiberPoint hm x.val),
      mk (α.map (tubeFiber U hm x).continuous) = mk γ := by
  let β : Path x x := γ.map (tubeBase U f).continuous
  let u : I → Vec (d+k) := fun t => (β t).val
  let w : I → ℂ := fun t => (γ t).val 0
  have hu : Continuous u := continuous_subtype_val.comp β.continuous
  have hw : Continuous w := (continuous_apply _).comp (continuous_subtype_val.comp γ.continuous)
  have ha : u 0 = x.val := congrArg Subtype.val β.source
  have hb : u 1 = x.val := congrArg Subtype.val β.target
  have hc : w 0 = sectionValue f x.val := by unfold w; rw [γ.source]; rfl
  have hd : w 1 = sectionValue f x.val := by unfold w; rw [γ.target]; rfl
  have hp (t) : w t ∈ punctured (roots f (u t)) :=
    (mem_region hm).mp (by rw [show Fin.cons (w t) (u t) = (γ t).val from Fin.cons_self_tail _]; exact (γ t).property.2)
  obtain ⟨E,h₀,hE⟩ := transport_over_path hm hu hg
  simp only [PlaneMotion.follows,comp_apply,ha] at hE
  let v : I → ℂ := fun t => (E.map t).symm (w t)
  have hv : Continuous v := E.joint_inverse.comp (continuous_id.prodMk hw)
  have he (t) : E.map t (v t) = w t := (E.map t).apply_symm_apply _
  have hv' (t) : v t ∈ punctured (roots f x.val) := ((hE t).1 _).mp (by rw [he]; exact hp t)
  have hv₀ : v 0 = sectionValue f x.val := (h₀ _).symm.trans ((he 0).trans hc)
  have hv₁ : v 1 = sectionValue f x.val := (E.map 1).injective (by rw [he,hd,(hE 1).2,hb])
  let α : Path (fiberPoint hm x.val) (fiberPoint hm x.val) :=
    { toFun := fun t => ⟨v t,hv' t⟩
      continuous_toFun := hv.subtype_mk _
      source' := Subtype.ext hv₀
      target' := Subtype.ext hv₁ }
  have hβ : mk (β.map (tubeSection U hm).continuous) = refl (tubeSection U hm x) :=
    congrArg (fun p : Path.Homotopic.Quotient x x => p.map (tubeSection U hm)) (base_null U β hn)
  let F : C(I × I,tube U f) :=
    { toFun := fun t => ⟨Fin.cons (E.map t.1 (v t.2)) (u t.1),(β t.1).property,
        (mem_region hm).mpr (((hE t.1).1 _).mpr (hv' t.2))⟩
      continuous_toFun := by
        have h : Continuous (fun t : I × I => E.map t.1 (v t.2)) :=
          E.joint.comp (continuous_fst.prodMk (hv.comp continuous_snd))
        fun_prop }
  refine ⟨α,(class_of_square F ?_ ?_ ?_ hβ).symm⟩
  · intro t
    apply Subtype.ext
    change Fin.cons (E.map t (v t)) (u t) = (γ t).val
    rw [he]
    exact Fin.cons_self_tail _
  · intro t
    apply Subtype.ext
    change (Fin.cons (E.map 0 (v t)) (u 0) : Vec ((d+k)+1)) = Fin.cons (v t) x.val
    rw [h₀,ha]
  · intro t
    apply Subtype.ext
    change (Fin.cons (E.map t (v 1)) (u t) : Vec ((d+k)+1)) = Fin.cons (sectionValue f (u t)) (u t)
    rw [hv₁,(hE t).2]

theorem exact_at_section (ho : IsOpen U) (hx : x.val ∈ good f) :
    LoopExactAt (tubeProj U f) (tubeSection U hm x) := by
  intro γ hγ
  let z : {t : tube U f // t.val ∈ overGood f} := ⟨tubeSection U hm x,hx⟩
  have h := generic_surjective (open_tube U f ho) isOpen_overGood (fun y _ => generic_overGood hm y) z
  obtain ⟨b,hb⟩ := h (FundamentalGroup.fromPath (mk γ))
  obtain ⟨p,hp⟩ := mk_surjective b.toPath
  have hg : FundamentalGroup.fromPath (mk p) = b := hp
  rw [← hg] at hb
  let q : Path (tubeSection U hm x) (tubeSection U hm x) := p.map continuous_subtype_val
  change mk q = mk γ at hb
  have hn : mk (q.map (tubeProj U f).continuous) = refl (baseProj U x) := by
    rw [mk_map,hb,← mk_map]
    exact hγ
  obtain ⟨α,he⟩ := vertical_tube hm x q (fun t => (p t).property) hn
  exact ⟨α.map (tubeFiber U hm x).continuous,fun _ => rfl,he.trans hb⟩

end ZilberPink.PathCover.PolynomialOpen
