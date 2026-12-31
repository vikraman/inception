add_cus_dep('slo', 'sls', 1, 'makeglossaries');
add_cus_dep('glo', 'gls', 1, 'makeglossaries');
add_cus_dep('acn', 'acr', 1, 'makeglossaries');
add_cus_dep('syi', 'syo', 1, 'makeglossaries'); # theme-syntax glossary
add_cus_dep('mci', 'mco', 1, 'makeglossaries'); # theme-machine glossary
add_cus_dep('tpi', 'tpo', 1, 'makeglossaries'); # theme-typing glossary
add_cus_dep('opi', 'opo', 1, 'makeglossaries'); # theme-optimised glossary
$generated_exts = [@generated_exts, qw(glo gls acn acr slg slo sls xdy mw syi syo mci mco tpi tpo opi opo)];
$clean_ext .= ' axp xcp blg vtc cut glo gls acn acr slg slo sls xdy glg ist nlg not ntn ptb bbl glo-abr glg-abr gls-abr mw syi syo mci mco tpi tpo opi opo';
$pdf_mode = 1;  # use pdflatex
$pdflatex = 'texfot pdflatex -interaction=nonstopmode -shell-escape %O %S';  # need shellescape for glossaries
$bibtex_use = 1.5;


sub makeglossaries {
    my ($base, $path) = fileparse($_[0]);
    pushd($path);
    system("makeglossaries $base");
    popd;
    return;
}
