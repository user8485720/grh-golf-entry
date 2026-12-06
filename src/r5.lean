-- Modified from lsernau/grh-lean, compact edition (commit 72fead10), Apache-2.0: comments removed, identifiers renamed, modules merged, and layout/whitespace compacted. See NOTICE.
import b5
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField ň Obj LineBundle PointFn AddObj Scheme ThetaTorus PeriodMap Category Over Spec IsLocalRing Fint attribute[local simp]pullback.lift_fst pullback.lift_snd Ρ.ÅŨ Èĵ Èå ÂὨ ÎŠ ῒ Ãὐ AddChar.map_add_eq_mul Finset.prod_ne_zero_iff Int.cast_smul_eq_zsmul funext_iff attribute[-simp]map_smul variable{V ι κ:Type}[ż V]{S}[IsReduced S][IsLocallyNoetherian S][Finite ι]{η:κ→_}(j:ι→κ)(Ἷ:@Áē ι S (η<|j ·))omit[Finite ι]in lemma LineBundle.Ρ.pi{K X t V}[Fintype K]{M:K→LineBundle X ι}{θ:ι→V→ℂ}{w:K→V}(h:∀l,(M l).Ρ (A:=⟨ℂ⟩) t (θ · (w l))):(LineBundle.pi M).Ρ t λμ↦∏l,θ (μ l) (w l):=by simp_all[Ρ]include Ἷ lemma ÏŃ{O A}[CommRing O]{e:∀i,V→(Over.mk (η i)⟶A)}(ἃ:∀i,Àῗ λv↦(lift (e i v) (𝟙 _)).1)(s:Àῗ λs:κ×V↦(e s.1 s.2).left)[Flat A.hom][IsProper A.hom](ἁ:Ç𝕲 S λt↦IsReduced (pullback A.hom t)){f:O→_}{F:κ→O→+*V→L[ℂ]V}(q:∀d i z,e i z≫f d=e i (F i d z))m o(ἀ:∀i y z,e i (y+z)=lift (e i y) (e i z)≫m)(ἄ:∀i,toUnit _≫o=e i 0):∃(_:Àώ A)(_:ÀÀ O A)(ε:∀_,V→+_),e=(ε · ·)∧∀c i z,c•e i z=e i (F i c z):=by obtain⟨t,_:Flat (A⊗A).hom⟩:=s.prod Ἷ s.1 (ἃ ·.1),Flat.comp (pullback.fst ..) _;have:=t.prod Ἷ s.1 (ἃ ·.1.1);refine let _:AddObj A:={AddGrpObj.mk (toAddMonObj:=⟨o,m,(λ_ A).inv_comp_eq_id.1 (?_:lift (toUnit A) (𝟙 A)≫_=_),(ρ_ A).inv_comp_eq_id.1 (?_:lift (𝟙 A) (toUnit A)≫_=_),(α_ A A A).inv_comp_eq.1 ?_⟩) (f (-1)) ?_ ?_ with add_comm:=?_};let _:=@ÀÀ.mk _ O _ A _ (λT↦@.ofMinimalAxioms _ _ _ _ ⟨flip (· ≫f ·)⟩ (have:=Å𝓅 (f:=f ·) ?_;(add_comp · · _)) (λ _ _↦(· ≫=?_|>.trans (comp_add ..))) (λ _ _↦(· ≫=(?_:_=_≫_))) (· ≫=(?_:_=𝟙 A))) λ _ _ _↦(assoc ..).symm;⟨.mk (toSmooth:=open HasRingHomProperty RingHom MorphismProperty Hom Pullback in smoothLocus_eq_top_iff.1 (À6 λy _↦have⟨k,_,_,t,a,H⟩:=ἁ (A.hom y);have⟨⟨x,b,a⟩,ἂ,u,n⟩:=And.intro ((isClosedMap _).specializingMap a) (Äὺ t);let⟨W,v,m,e⟩:=ËΑ ((mem_preimage _).2 (a▸n ⟨⟩));let:=(appLE _ ἂ W e).1.toAlgebra;b.mem_open (smoothLocus _).2 ((formallySmooth_stalkMap_iff ἂ u W v e m).2 (@.of_formallySmooth_fiber _ _ _ _ _ (flat_appLE _ u v _) (finitePresentation_appLE _ u v _) _ _ _ _ ⟨rfl⟩ (smooth_algebraMap.1 (ÄŠ.1 (ÁĎ (.paste_horiz (.of_horiz_isIso ⟨(fiberToSpecResidueFieldIso ..).2.w⟩) (ËĈ (.of_horiz_isIso_mono ⟨id_comp _⟩) (Spec.map _ _))) (by erw[←Hom.comp_apply,u.SpecMap_appLE_fromSpec _ v,Hom.comp_apply,v.fromSpec_primeIdealOf,a];exact instDescendsAlongSchemeSmoothMinMorphismPropertySurjectiveFlatQuasiCompact.1 (ËĈ (.paste_vert (.of_hasPullback ..) (.of_hasPullback _ t)) (id (closedPoint k))).flip (by and_intros<;>infer_instance) (ÁĎ (.of_hasPullback ..) (comp_mem _ _ _ inferInstance ((Êᾨ t).Îł _ (Opens.ι _) ((pullback.snd _ t).dense_smoothLocus_of_perfectField|>.nonempty_iff.2 (exists_preimage_pullback x _ a).nonempty).to_subtype (by simp[←smoothLocus_eq_top_iff,←preimage_smoothLocus_eq])))))))).1)))) λm ἀ↦m.cast_smul_eq_nsmul O (𝟙 A)▸s.2.Æί _ _ λz↦congr($(q m _ ((m⁻¹:ℂ)•z.2)).1).trans (by simp[←smul_assoc,ἀ]),‹_›,(.mk' _<|ἀ ·),rfl,q⟩<;>exact Àῗ.hom_ext ‹_› (by simp+zetaDelta[←ἀ,q,←assoc,Hom.add_def,AddMonObj.add]<;>grind)
unseal ň.ῃ ň.ÁÓ in
theorem Î𝔃{E}[Field E][Ὕ E]{D:ὑ E}{R}{π:S⟶Spec R}
  {φ:𝓞 E→+*R}(ἕ:Mono (Ą φ))(ἓ:∀i c,(preimage (η i≫π≫Ą φ)).hom c=Φ v₀
  c.val){g ℓ:κ→_}{c:D.Âὠ→LineBundle S D.T}{x:∀k,ThetaTorus D (g k) (ℓ k) V}
  (ἁ:∀ω,(c ω).ᾛ)[Fintype D.Âὠ](Ἑ:(pi c).Ϥ π)(ἇ:
  ∀i ω,(c ω).Ρ (η i) ((x i).ᾓ · ((x i).Àᾙ ω)))(Ἐ:
  IsUnit (φ (star D.β-D.β)))(ἑ:IsUnit (Nat.card D.T:R))(ἔ:Ç𝕲 S λt↦∃𝔭,
  Æὶ D.r D.i (Èϟ D.T D.r) c t 𝔭)(ἐ:∀t s,∃o,∀(l:D.T)k,l+k∈[o,-o,
  s-o]→t∈(c ⟨l,D.Ç𝓊 l.2⟩).opens k):∃X:ThetaFamily D S (π≫Ą φ),
  ∀i,∃m:TorusModel (X:=X) (η i) (x i).toPeriodMap,m.θ=λμ v↦(x i).ᾓ v μ:=by
  have u:=@Valuation.one_apply_le_one ℂ NNReal
  have⟨A,N,e,hN@⟨hn,_,_⟩,_,ἀ,ἅ,Ἅ,ἂ⟩:=Ïὦ j Ἷ ἁ
    (Nat.le_of_lt D.three_le_r) D.degree_spec.1 (x · |>.ÇÞ)
    (λi↦have k z:ÆÇ _ λ _↦⟨_,u _⟩:=⟨1,by
                                simpa using(x i).ÇÞ z⟩
    (x i).ÍÆ (φ:=
      algebraMap ..) (by tauto) (x i).Â𝒷 k (λ _↦k _) (ἇ i)) ἔ
  have Ἆ:Àῗ λi↦(toUnit (Over.mk (η i))).1:=⟨‹_›,Ἷ.of_comp⟩
  obtain⟨Ἇ,⟨a,ἄ,Ἁ⟩,b,-,Ἂ⟩:=ἂ.prod Ἷ ἂ.1 (ἅ ·.1),D.exists_padding
  choose σ Ἀ Ἄ using(Ἆ.É𝓾 (hW:=ἁ ·) hN (ἇ · _) (ἀ · _))
  have H(a:Fin (D.r-3)→𝓞 E)(c:𝓞 E)(h:star c*c+3+∑l,star (a l)*a l=D.r)
    (ψ:=λc:_×_↦ite (c.1=1) (fst ..) (ite (c.2=1) (snd ..) (toUnit _≫σ 0)))(b:=by
    simp+zetaDelta[←comp_left,-lift_left,Ἀ,ἀ,ἄ]):=
    let P b:=Èĵ (cond b a 1) (cond b c 0)
    have q b:
      Ä𝖚 (P b) D:=by cases b<;>simp[Ä𝖚,P,D.three_le_r,←h]<;>ring
    (Ïž (λb a↦
      ((x a.1.1).ÂὨ (Èå (P b) (P !b)) · a.1.2 a.2)) Ἇ (.pi λl↦hn.pull
    (ψ (Èå (P false) (P true) l)).1) (ÅĴ (λ _↦.pi) b) λb μ s↦
    let y:=∑l,star (P b l).1•μ (.inr l)-∑l,star (P (!b) (.inr l)).1•μ (.inl (.inr l))
    (ἐ _ y).elim λo a↦let ν:=Sum.elim (cond · (y-o) o) (μ∘.inl∘.inr)
      ⟨_,by exact⟨⟨a 0 _ (by simp),a 0 _ (by simp)⟩,⟨⟩⟩,λq↦Sum.elim (μ∘.inr-(·.1•q)
        ∘P b) (ν+(·.1•q)∘P !b),_,((((ἁ 0).mul (ἁ 0)).1 (o,y-o) (μ (.inl (.inl true)),
    μ (.inl (.inl false)))).1.mul (𝔍 ((ἑ.map (toSpecΓ R≫
        π.appTop).hom).unit⁻¹.1*↑(D.Èὥ.relIndex D.T).sqrt))).pull (A⊗A).hom,λ⟨⟨i,u⟩,
        v⟩U↦by simp[ÀŤ,ἇ ..,by simpa[ἇ ..]using U,P,ν,↓Over.w,mul_assoc,
        ←by simpa[P,ν,mul_assoc]using(x i).ÍῺ (w:=u) (q b) rfl (q !b) (μ:=
        μ∘.inr) (μ':=ν) (by simp[ν,y,P]) v,mul_left_comm ((x i).ᾓ o 0)⁻¹]⟩).elim
      λ _ H↦(Ἇ.É𝓾 H.1 (Å𝖖 _ (λ _↦hN) (Pi.hom_ext _ _))
      H.2.1 λz↦.pi (t:=(Pi.lift λk↦e _ _).1) λk↦by
      simpa[←comp_left]using ἀ _ _).imp λ _ k↦And.intro (k.1 ⟨⟨·,·⟩,·⟩) (k.2▸H.2.2)
  obtain⟨g,ἒ,-⟩:=H a (-1) (by simp[←Ἁ])
  let μ k:=g≫Pi.π _ (.inr (.inr k))
  choose f q using(Áὄ (x:=·)|>.1 (ἄ.ge ⟨⟩) (AddSubgroup.ofSub {d|∃f,∀i a,
    e i a≫f=e i ((x i).ᾖ d a)} ⟨1,𝟙 _,by simp⟩ λ _⟨f,h⟩_⟨k,l⟩↦⟨lift k f≫μ
    (.inl true),by simp[*,μ,←assoc,neg_add_eq_sub,sub_eq_add_neg]⟩).toIntSubmodule
    λ| _,⟨l,rfl⟩=>⟨lift (𝟙 A) (𝟙 A)≫μ (.inr l),by simp[μ,ἒ,←assoc]⟩)
  obtain⟨_,_,e,rfl,ἄ⟩:=ÏŃ j Ἷ ἅ ἂ Ἅ
    q (μ (.inl false)) (σ 0) (by simp[μ,ἒ,←assoc]) (by simp[Ἀ])
  let ψ(c:𝓞 E×𝓞 E):=c.1•fst A A+c.2•snd A A
  have G i l h:=by simpa using(Àó (hN.Ã𝕡 (by simp)
    (Æ ((x i).Áὤ · |>.2 l h 0)▸ἀ i _)
    ((ἀ i 0).Âı (by simp[(x i).Áὢ.Âģ h]))):)
  have w:D.ÈĠ N.ŗ:=by
    simp_rw[ὑ.ÈĠ,ύ.Áū,←forall_and]
    intro T y z
    have w{c a}h(y z:T⟶A):=(H a c h ψ).elim λg k↦by
      simpa-implicitDefEqProofs[ψ,λl↦(Ἇ.hom_ext (by simp[*,←assoc]):g≫Pi.π _ l=
        ψ (Èå (Èĵ a c) (Èĵ 1 0)
        l)),-lift_left,←Æᾟ,←comp_left]using(congr($(k.2).pull (lift y z).1))
    have:=congr(($(w Ἁ z 0)-$(@w (-1) a (by simp[←Ἁ]) z y),$(w Ἂ y 0)-$(w Ἂ y z),
      $(w Ἂ z 0)-$(@w (-star D.β) b (by simp[←Ἂ,mul_comm]) z z),
      $(w Ἁ y 0)-$(w Ἁ y (star D.β•z))))
    simp[ύ.Ὄ,ύ.Àí,sub_smul,
      D.star_beta]at this⊢;clear*-this;grind[sub_eq_add_neg]
  have ἆ i:=ÉΟ (A:=A) (η i)
  let L i:(.mk (η i)⟶A)→ₗ[𝓞 E]_:=((ἆ i).pointEquiv (T:=𝟙__)).symm.1
  have H i u:(L i u).1=(lift u (𝟙 _)).1:=
    pullback.hom_ext (by simpa using!(ἆ i).1.lift_fst ..) (by simpa using!(L i u).w)
  have U i d h:=by refine((x i).ÎῺ d h (hN.Äz (ἆ i).1) ?_
    (.comp (L i) (e i)) ?_ ?_ ?_)<;>simp+contextual[ύ.Áū,
    w.1 _,↓(ἆ _).Éῴ,H,ἀ,G];apply ἅ
  have ἃ:=Îϳ ἂ.2 (U ·.1 · · |>.choose_spec.2.2.2)
  choose u t using(U · (Âᾔ E D.Μ) (by simp;infer_instance))
  let ς:
    D.Âὠ→ₗ[𝓞 E]_:=by use! σ<;>exactλa b↦Ἆ.hom_ext λi↦ÿ.1 (by
              simp[Ἀ,ἄ,PeriodMap.Àᾙ,ᾖ,←Çℸ,←map_add,
                ←map_sub];exact G i _ ⟨_,by simp,rfl⟩)
  refine⟨{
    A:=A,N:=N,class_laws:=w,relative_dim:=ἃ,embeds:=hN,η:=ς
    theta_law t T _ _ q h:=by
      as_aux_lemma=>
        have L i l k:=by simpa[thetaShift_apply,←eq_inv_mul_iff_mul_eq₀,
          ←PeriodMap.Àᾙ.eq_1]
          using((x i).Äΰ (s:=l) (ÅΎ _) k)
        choose W r Ἃ hW v usingλl m↦((ἐ _ m).elim λo H↦⟨_,_,(((ἁ _).mul (ἁ 0)).1
          (-o-l,m-o) (m-o-l,-o)).1,Àὃ.2 ⟨H l _ (by simp),H 0 _
          (by simp)⟩,by simp+contextual[ἇ ..,sub_eq_add_neg,field,zero_add (_:V)▸L ..]⟩:
          ∃W r,IsRegularOn r W∧ß t W∧∀i,ß (η i) W→ r _ (η i)=
          (x i).bicharacter (ÂϘ ..) m)
        have F f g(h:=by simp+contextual[v,bicharacter_neg_eq_swap])(a:IsRegularOn f _∧
          IsRegularOn g (iInf W.uncurry):=
          by simp+contextual[IsRegularOn,Ἃ _ _ _]):=a.elim Ἆ.ÂÓ h _ t (by simp[hW])
        refine⟨λs↦⟨(r s · _ t),F _ 1,λ _ _↦F _ (_ *_)⟩,λs u↦F ..,λu s↦
          Îᾐ _ _ λl m B y a b↦⟨⟨u.1•l-s,by simp[N.5,
          Æâ.1 a,↓ÆῪ,smul_smul,AddChar.val_isUnit,IsUnit.map,
          -AddChar.coe_mk]⟩,λj↦?_⟩,λs h↦ÃῬ λ _ _ _ _ a↦ἂ.ÂÓ
          (hn.1 ..).1 (hn.1 ..).1 (by simp+contextual[ἀ ..,ÎΉ _ s
          h]) _ _ a,by simpa using ἑ.map (preimage (t≫π)).hom,
          λs h↦by simpa using! F (∑l:D.lagrangian.addSubgroupOf D.T,r s l^2) 0 (by
          simp+contextual[v];exactλi _↦(((x i).bicharacter _^2).compAddMonoidHom
          (AddSubgroup.subtype _)).sum_eq_zero_iff_ne_zero.2
            (h∘(x i).Îᾣ s∘Åľ))⟩
        let f:=Àℨ (σ ⟨s,D.Ç𝓊 s.2⟩)
        have w:=by simpa[f,←h.Êŭ]using h.ÎÂ u.1=≫f.1
        have R m:=((Ἃ s m).pull A.hom).mul (hn.1 l (u.1•(s+m))).1
        choose _ H using(x · |>.Ëu u)
        simpa[↓ÆῪ,←Ἃ _ _ _,hW,f,←w,-comp_add]using! ἂ.ÂÓ ((R j).mono
          ί) (((R m).mul ((hn.1 ..).1.pull ((u.1•𝟙 A)≫f).1)).mono ÀØ) (by
          simp+contextual[v,ἀ ..,L,H,←comp_left,field,f,Ἀ,←map_zsmul,←map_add])
          _ (y≫q.1) (by simp[f,←w,ß.comp,hW,-comp_add];tauto)
    signature b _ s _:=ÈῊ
      s▸by as_aux_lemma=>simpa using(Íᾛ ἃ _).imp λV⟨z,m,J⟩↦⟨z,_,
      J rfl,.Ïn (Éῌ Ἷ) (λ⟨i,_,E⟩↦(x (j i)).4.elim λε ἅ↦
      ((u _).Íℇ (F:=(x (j i)).ᾖ) (by simp
      [t,←ἄ]) (J E) (ἆ _) (x (j i)).isPeriodMap.Éῶ).2 (by
      use ε.symm ((1,0),0),?_,?_,Φ v₀ (star D.β.val-D.β)•.fst ..∘ₗ.fst ..∘ₗε.1<;>
        simp+contextual[by simpa[←E]using ἓ (j i),←ε.injective.eq_iff,D.emb_beta_eq_of_ne,
        λa z↦by simpa using congr($(ἅ a) (ε z)),Prod.ext_iff,sub_mul,map_smul])) _
      (.map _ (by simpa[←assoc]using Ἐ.map (preimage
        (S.fromSpecStalk (s (closedPoint _))≫π)).hom))⟩
    eq_of_list_eq _ _ h b:=Ἑ.ext (by simpa[←Ἄ]using! congr(pi $(Æ b))) (ἕ.1 _ _ h)},
    λi↦⟨⟨ἓ i,_,_,_,(t i).1,λc w↦by simpa[*,ᾖ]using!((L i).map_smul
    c (e i ((x i).Q w))),(by simpa[t]using! congr(L i $(Ἀ · i))),(t i).2.2.1⟩,rfl⟩⟩
