import ZilberPink.CharacterTubeInject

/-!
# The exact sequence of the moving pointed punctured planes
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover unitInterval Path.Homotopic.Quotient
namespace Family
variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) (x : B)

def projection : C(D.Tube,B) := ⟨fun u => u.val.1,continuous_fst.comp continuous_subtype_val⟩

def projLoops := FundamentalGroup.map D.projection (D.mark x)

def sectionLoops := FundamentalGroup.map D.mark x

theorem splits : (D.projLoops x).comp (D.sectionLoops x) = MonoidHom.id (FundamentalGroup B x) := by
  ext g
  obtain ⟨γ,hγ⟩ := mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  rfl

theorem advance (u : I × I → B) (hu : Continuous u) :
    ∃ H : C((I × I) × ℂ,ℂ), (∀ t z, H ((0,t),z) = z) ∧ ∀ p,
      H (p,(D.X (u (0,p.2))).w.val) = (D.X (u p)).w.val ∧
        ∀ z ∈ punctured (D.X (u (0,p.2))).P, H (p,z) ∈ punctured (D.X (u p)).P := by
  obtain ⟨H,hH,h⟩ := Slide.forward_square (D.slide u hu) (D.basepoint.comp hu) (fun _ => Finset.mem_insert_self ..)
  refine ⟨H,hH,?_⟩
  rintro ⟨s,t⟩
  obtain ⟨h₁,h₂⟩ := h s t
  refine ⟨h₁,fun z hz => ?_⟩
  by_cases he : z = (D.X (u (0,t))).w.val
  · subst z
    exact h₁.symm ▸ (D.X (u (s,t))).w.property
  exact fun hn => h₂ _ (fun hv => (Finset.mem_insert.mp hv).elim he hz) (Finset.mem_insert_of_mem hn)

theorem vertical_loop (γ : Path (D.mark x) (D.mark x))
    (hγ : (γ.map D.projection.continuous).Homotopic (Path.refl x)) :
    ∃ δ : Path (D.X x).w (D.X x).w, γ.Homotopic (δ.map (D.inclusion x).continuous) := by
  obtain ⟨G⟩ := hγ
  obtain ⟨H,h₀,hH⟩ := D.advance G G.continuous
  let w := fun p : I × I => H (p,(γ p.2).val.2)
  have hw : Continuous w := H.continuous.comp (continuous_id.prodMk
    (continuous_snd.comp (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))))
  have he (p) : w p ∈ punctured (D.X (G p)).P := by
    apply (hH p).2
    rw [G.apply_zero]
    exact (γ _).property
  have hb (s t) (ht : γ t = D.mark x) (h : G (s,t) = x) : w (s,t) = (D.X x).w.val := by
    have hs := (hH (s,t)).1
    have hx : G (0,t) = x := by rw [G.apply_zero]; exact congrArg D.projection ht
    rw [hx,h] at hs
    unfold w
    rw [ht]
    exact hs
  have hs (t) : w (1,t) ∈ punctured (D.X x).P := by
    have ht := he (1,t)
    rw [G.apply_one] at ht
    exact ht
  let δ : Path (D.X x).w (D.X x).w := {
    toFun := fun t => ⟨w (1,t),hs t⟩
    continuous_toFun := (hw.comp (continuous_const.prodMk continuous_id)).subtype_mk hs
    source' := Subtype.ext (hb _ _ γ.source (G.source _))
    target' := Subtype.ext (hb _ _ γ.target (G.target _)) }
  refine ⟨δ,⟨{
    toFun := fun p => ⟨(G p,w p),he p⟩
    continuous_toFun := (G.continuous.prodMk hw).subtype_mk _
    map_zero_left := fun t => Subtype.ext (Prod.ext (G.apply_zero t) (h₀ t _))
    map_one_left := fun t => Subtype.ext (Prod.ext (G.apply_one t) rfl)
    prop' := ?_ }⟩⟩
  intro s t ht
  change (⟨_,_⟩ : D.Tube) = γ t
  rcases ht with rfl|ht
  · rw [γ.source]
    exact Subtype.ext (Prod.ext (G.source s) (hb s 0 γ.source (G.source s)))
  rw [mem_singleton_iff] at ht
  subst t
  rw [γ.target]
  exact Subtype.ext (Prod.ext (G.target s) (hb s 1 γ.target (G.target s)))

theorem exact_tube : (D.vertical x).range = (D.projLoops x).ker := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨γ,hγ⟩ := mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    rfl
  intro h
  obtain ⟨γ,hγ⟩ := mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  obtain ⟨δ,hδ⟩ := D.vertical_loop x γ (Path.Homotopic.Quotient.eq.mp h)
  exact ⟨.fromPath (.mk δ),Path.Homotopic.Quotient.eq.mpr hδ.symm⟩

end Family

end
end ZilberPink.Energy.Characters
