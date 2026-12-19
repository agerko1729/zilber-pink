import ZilberPink.RiemannArithmeticGraph

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

namespace Arrow

variable {M : Model P n} {N : Model P m} (H : Arrow M N)
    {M' : Model Q n} {N' : Model Q m} {σ : ℂ ≃+* ℂ}
    (h : M.Conjugate σ M') (k : N.Conjugate σ N')

def moved := k.map ∘ H.map ∘ h.symm.map

theorem moved_proj (x : M'.Ω) : N'.π (H.moved h k x) = M'.π x := by
  apply Subtype.ext
  change (N'.π (k.map (H.map (h.symm.map x)))).val = _
  rw [k.proj,H.proj,h.symm.proj,σ.apply_symm_apply]

theorem moved_graph (x : M'.Ω) (y : N'.Ω) :
    H.moved h k x = y ↔ ∀ p ∈ H.equations,
      MvPolynomial.eval (coords M' N' x y) (p.map σ.toRingHom) = 0 := by
  have ht : coords M' N' x y = σ.toRingHom ∘ coords M N (h.symm.map x) (k.symm.map y) := by
    funext i
    cases i with
    | inl i =>
      change _ = σ (M.F.pos (h.symm.map x) i)
      rw [h.symm.pos,comp_apply,σ.apply_symm_apply]
      rfl
    | inr i =>
      change _ = σ (N.F.pos (k.symm.map y) i)
      rw [k.symm.pos,comp_apply,σ.apply_symm_apply]
      rfl
  have he : H.moved h k x = y ↔ H.map (h.symm.map x) = k.symm.map y :=
    k.equiv.eq_symm_apply.symm
  rw [he,H.graph_iff,ht]
  simp only [← MvPolynomial.map_eval,map_eq_zero]

theorem isClosed_moved : IsClosed {u : M'.Ω × N'.Ω | H.moved h k u.1 = u.2} := by
  have hc : Continuous (fun u : M'.Ω × N'.Ω => coords M' N' u.1 u.2) := by
    refine continuous_pi fun i => ?_
    cases i with
    | inl j => exact (M'.F.controlled_pos j).continuous.comp continuous_fst
    | inr j => exact (N'.F.controlled_pos j).continuous.comp continuous_snd
  simp_rw [H.moved_graph h k,setOf_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq ((p.map σ.toRingHom).continuous_eval.comp hc) continuous_const

theorem continuous_moved : Continuous (H.moved h k) := by
  let f := H.moved h k
  apply continuous_iff_continuousAt.mpr
  intro x
  let t := M'.π x
  let z : M'.Ω → ℂ := fun w => (M'.π w).val
  have hz : Continuous z := M'.S.A.cont
  let u (i : N'.S.I) := N'.S.branch t i ∘ z
  have hu (i) : Continuous (u i) := (N'.S.A.chart _).cont.comp hz
  have hc (i) : u i x = N'.S.list t i := N'.S.branch_center t i
  obtain ⟨j,hj⟩ := N'.S.list_surj (H.moved_proj h k x)
  have hd (i) : ∀ᶠ w in 𝓝 x, f w = u i w → i = j := by
    by_cases hi : i = j
    · exact .of_forall fun _ _ => hi
    have hn : (x,u i x) ∉ {v : M'.Ω × N'.Ω | f v.1 = v.2} :=
      fun he => hi (N'.S.list_inj t ((hc i).symm.trans (he.symm.trans hj.symm)))
    exact ((continuous_id.prodMk (hu i)).continuousAt.eventually
      ((H.isClosed_moved h k).isOpen_compl.eventually_mem hn)).mono fun _ h₀ he => (h₀ he).elim
  refine (hu j).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [hz.continuousAt.eventually (N'.S.branch_eq_list t),eventually_all.mpr hd] with w hw hi
  obtain ⟨e,he⟩ := hw (M'.π w) rfl
  obtain ⟨i,he'⟩ := N'.S.list_surj (H.moved_proj h k w)
  obtain ⟨a,rfl⟩ := e.surjective i
  have ha : f w = u a w := ((he a).trans he').symm
  rwa [hi a ha] at ha

def conjugate : Arrow M' N' := ⟨H.moved h k,H.continuous_moved h k,H.moved_proj h k⟩

theorem conjugate_map (x : M.Ω) : (H.conjugate h k).map (h.map x) = k.map (H.map x) := by
  change k.map (H.map (h.symm.map (h.map x))) = _
  rw [h.symm_map]

end Arrow

end
end ZilberPink.RiemannCover
